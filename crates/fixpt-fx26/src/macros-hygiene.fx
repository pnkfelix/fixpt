;;; Hygiene, in FX-26 (`docs/research/binding-shapes.md`, step 3; `macros/hygiene.rs`): each
;;; alias an expansion left free made the name it stands for where its macro is defined. Part of
;;; the expander: loaded by `macros-shapes.fx`, which takes the instances of the expander's parts
;;; it loads from here; loading `macros-shaper.fx`.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define shaper-module ((proj (load-module "fx26:macros-shaper.fx") rs re rm rc rp)))
(define walk-module (with shaper-module walk-module))
(define tree-module (with shaper-module tree-module))
(import tree-module with-headed? expression-opened?)
(define fresh-module ((proj (load-module "fx26:macros-fresh.fx") rs re rm rc rp)))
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
        env-any-shape? env-lookup env-levels binder-name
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

;; Where `s` is: its start and end.
(define syn-span (->* (syn) (tupleof int int))
  (lambda (s)
    (tagcase s
      (lst (items d a b x) (tuple a b))
      (dotted (items t d a b x) (tuple a b))
      (atom (d a b x) (tuple a b))
      (else y (tuple 0 0)))))

;;; ------------------------------------------------------------ aliases resolved

;; Hygiene, one mechanism (`binding-shapes.md`, step 3; `macros/hygiene.rs`): top-level form `x`,
;; after expansion, each alias an expansion left free, `%~K.N:x`, made the name it stands for where
;; its macro is defined (`def-env-of`): a top-level macro's the top level's, written so (`(with
;; #%toplevel x)`, `#%toplevel:x`); a file's macro's the file's value, `(with §shared:key x)`, else
;; the standard one, `(with #%fx x)`; a module file's own macro's the plain name, a binder at the
;; use that would capture it renamed, `§x~N`, and each reference to that binder; an alias the
;; expansion bound, here or at the top level before, a name of its own. Itself if it has no alias.
;; No alias reaches the checker. A captor's tag is `tag`'s, the expander's (`macros-fresh.fx`'s
;; `captor-tag`), whose instance this one is not.
(define-type tagger (subr parses () string))
(define aliases-resolved (->* (fails syn def-envs tagger) syn)
  (lambda (fail x hs tag)
    (if (not (alias-in? x))
        x
        (let* ((c (confirm-read fail x)) (w (walked fail x #t)) (root (extract w 1))
               (found (extract w 2))
               (made (aliases-written fail found hs (root-binders fail root x) x
                                      (tuple (the parts nil) (the ints nil))))
               (fresh (captors-named (extract made 2) nil tag))
               (written (append (captors-renamed found fresh (binders-renamed fresh nil))
                                (extract made 1))))
          (begin (aliases-defined-in fail root x)
                 (with-parts x nil written))))))
(define-type ints (listof int acyclic))
;; Whether `s` holds an alias, outside quotes.
(define alias-in? (->* (syn) bool)
  (lambda (s)
    (tagcase s
      (atom (d a b x) (and (syn-symbol? s) (not (string=? (alias-base (syn-name s)) ""))))
      (lst (items d a b x)
        (let ((h (head-sym s)))
          (and (not (or (symbol=? h 'quote) (symbol=? h 'quasiquote) (symbol=? h '%datum)))
               (aliases-in? items))))
      (dotted (items t d a b x) (or (aliases-in? items) (alias-in? t)))
      (else y #f))))
(define aliases-in? (->* (syns-a) bool)
  (lambda (xs) (and (not (null? xs)) (or (alias-in? (car xs)) (aliases-in? (cdr xs))))))
;; Each free alias `found` reaches, by its node's path, what it is written
;; as, onto `out`'s; and onto its binders, each binder at a use that would
;; capture a name a module file's own macro introduces (none of `top`, the
;; form's own definitions, which are the file's items).
(define-type parts (listof (tupleof addr syn) acyclic))
(define-type written-of (tupleof parts ints))
(define aliases-written (->* (fails found def-envs ints syn written-of) written-of)
  (lambda (fail fs hs top x out)
    (if (null? fs)
        out
        (aliases-written
          fail (cdr fs) hs top x
          (let ((at (extract (car fs) 1)) (env (extract (car fs) 2)))
            (tagcase (node-kids at)
              (k-ref (n d free)
                (let* ((base (alias-base (§symbol->string n)))
                       (h (def-env-of (alias-made (§symbol->string n)) hs))
                       (within (or (= (extract h 1) 2) (= (extract h 1) 5)))
                       (inst (or (instance-named? base free h) (member-named? base free d h)
                                 (desc-member? base free d h))))
                  (if (or (string=? base "") (bound-in? n d env)
                          (and (not within) (alias-defined? n d)))
                      out
                      (let* ((u (confirmed! fail n base h hs (node-syn at)))
                             (parts (cons (tuple (node-path at)
                                                 (alias-written fail base d free h (node-syn at)))
                                          (extract out 1))))
                        (cond
                          ;; Every binder nearer than the one meant: a top-level module's
                          ;; macro's item of the module's, the item's (kind 5).
                          (within
                           (let ((cs (captors-but (§string->symbol base) d h env top x)))
                             (tuple parts (captors-noted fail cs top base #f (node-syn at) x
                                                         (extract out 2)))))
                          ;; Through `#%opened`, the innermost `with` of an expression's module,
                          ;; which nothing captures: its own, none nearer.
                          ((and inst (opened? h) (null? (opened-names h)))
                           (let* ((o (extract (extract h 8) 4))
                                  (in (opened-reached? fail (env-levels env) (extract o 1)
                                                       (extract o 2) x base (node-syn at))))
                             (begin (opened-checked fail (if in nil (list -3)) "" base
                                                    (node-syn at))
                                    (tuple parts (extract out 2)))))
                          ;; Through the path a `module`'s macro's use came by.
                          ((and inst (opened? h))
                           (let ((root (§symbol->string (module-root (car (opened-names h))))))
                             (tuple parts (captors-noted fail (opened-checked fail (opened-captors
                                                                                    h env)
                                                                              root base
                                                                              (node-syn at))
                                                         top root #t (node-syn at) x
                                                         (extract out 2)))))
                          (inst
                           (tuple parts (captors-noted fail (inst-captors h env) top
                                                       (§symbol->string (extract h 2)) #t x x
                                                       (extract out 2))))
                          (else (tuple parts (extract out 2))))))))
              (else y out)))))))
;; Whether a `module`'s macro's `h` is of a use that came by a module opened (`def-more`); its
;; expression's names, if a path.
(define opened? (->* (def-env) bool)
  (lambda (h) (and (= (extract h 1) 4) (>= (extract (extract (extract h 8) 4) 1) 0))))
(define opened-names (->* (def-env) names) (lambda (h) (extract (extract (extract h 8) 4) 3)))
;; Whether levels `ls` hold the module the expression at `a`..`b` opens, refused at `s` (alias
;; `base`'s) if it is no `with`'s in form `x` or a `with` of another expression is nearer, which
;; `#%opened` would name (`macros/hygiene.rs`'s).
(define opened-reached? (->* (fails levels int int syn string syn) bool)
  (lambda (fail ls a b x base s)
    (and (not (null? ls))
         (tagcase (car ls)
           (lv-shape (n)
             (let ((m (node-syn n)) (why (string-append "`" base "`, which a macro of a `module` "
                                                        "names, where the module ")))
               (cond ((and (= (syn-start m) a) (= (syn-end m) b))
                      (or (with-opened-in? x m)
                          (begin (fail-at fail (string-append why "is opened by an expression no "
                                                              "name holds, not a `with`'s: not "
                                                              "yet, bind the module to a name "
                                                              "and open that")
                                          s)
                                 #f)))
                     ((with-opened-in? x m)
                      (begin (fail-at fail (string-append why "an expression makes is opened, "
                                                          "within a `with` of another "
                                                          "expression: not yet, bind the inner "
                                                          "module to a name and open that")
                                      s)
                             #f))
                     (else (opened-reached? fail (cdr ls) a b x base s)))))
           (else y (opened-reached? fail (cdr ls) a b x base s))))))
;; Whether `m` is the module a `with` in `s` opens that an expression makes (`with_opened`).
(define with-opened-in? (->* (syn syn) bool)
  (lambda (s m)
    (tagcase s
      (lst (items d a b y)
        (or (and (> (len items) 2) (with-headed? s) (= (syn-start (nth items 1)) (syn-start m))
                 (= (syn-end (nth items 1)) (syn-end m)) (expression-opened? m))
            (with-opened-each? items m)))
      (else y #f))))
(define with-opened-each? (->* (syns-a syn) bool)
  (lambda (xs m)
    (and (not (null? xs)) (or (with-opened-in? (car xs) m) (with-opened-each? (cdr xs) m)))))
;; The binders at the use that would capture the first name of the path a `module`'s macro's use
;; came by, `h`'s: between the use and the module opened; -2 if a module opened between may give
;; it, -3 if that is not around the use (`macros/hygiene.rs`'s).
(define opened-captors (->* (def-env env) ints)
  (lambda (h env)
    (let ((o (extract (extract h 8) 4)))
      (captors-to (module-root (car (extract o 3))) env (extract o 1) (extract o 2) 0 nil))))
(define captors-to (->* (symbol env int int int ints) ints)
  (lambda (n env a b from out)
    (let ((l (env-lookup env n #f from binder-name)))
      (case (extract l 1)
        ((0) (captors-to n env a b (extract l 3) (cons (extract l 2) out)))
        ((1) (let ((m (node-syn (extract l 2))))
               (cond ((and (= (syn-start m) a) (= (syn-end m) b)) out)
                     ((and (known-at? m) (not (gives-at? m n)))
                      (captors-to n env a b (extract l 3) out))
                     (else (cons -2 out)))))
        (else (cons -3 out))))))
;; `cs`, refused at `s` if they say a module opened may give `root`, or `base`'s use came by none
;; opened around it.
(define opened-checked (->* (fails ints string string syn) ints)
  (lambda (fail cs root base s)
    (cond ((int-in? -2 cs)
           (begin (fail-at fail (string-append "`" root "`, the module a macro's use came by, "
                                               "where a `with` or `include` around the use may "
                                               "give it: not yet")
                           s)
                  nil))
          ((int-in? -3 cs)
           (begin (fail-at fail (string-append "`" base "`, which a macro of a `module` names, "
                                               "where the module its use came by is not opened "
                                               "around it: not yet")
                           s)
                  nil))
          (else cs))))
;; Whether alias `base` names a value a module shows, or its frame holds, its macro's `h` used
;; where the module is opened (kind 4): `(with name base)`, `(with (with name frame) base)`.
(define member-named? (->* (string int bool def-env) bool)
  (lambda (base free d h)
    (and (= (extract h 1) 4) (not d) (or (= free 0) (= free 3))
         (or (name-in? (§string->symbol base) (extract h 3))
             (name-in? (§string->symbol base) (extract (extract h 8) 6))))))
;; Whether `base`, a description the template names as a type is named (free 1), is one the
;; module whose macro's `h` is shows, or its frame holds (`def-more`'s seventh and eighth).
(define desc-member? (->* (string int bool def-env) bool)
  (lambda (base free d h)
    (and (= (extract h 1) 4) d (= free 1)
         (or (name-in? (§string->symbol base) (extract (extract h 8) 7))
             (name-in? (§string->symbol base) (extract (extract h 8) 8))))))
;; The frame description `base` is reached through, `h`'s, in a list of one; none if shown.
(define desc-framed-by (->* (string def-env) names)
  (lambda (base h)
    (if (and (not (name-in? (§string->symbol base) (extract (extract h 8) 7)))
             (name-in? (§string->symbol base) (extract (extract h 8) 8)))
        (list (extract (extract h 8) 5))
        nil)))
;; The frame `base` is reached through, `h`'s, in a list of one; none if the module shows it.
(define framed-by (->* (string def-env) names)
  (lambda (base h)
    (if (name-in? (§string->symbol base) (extract (extract h 8) 6))
        (list (extract (extract h 8) 5))
        nil)))
;; Every binder of `n` in `env` but, where the module whose macro's `h` is used in its items (kind
;; 5) is in form `x`, the one `n` means where the macro is defined (`inside_meant`), and those
;; beyond it, which capture nothing.
(define captors-but (->* (symbol bool def-env env ints syn) ints)
  (lambda (n d h env top x)
    (let ((ms (if (= (extract h 1) 5)
                  (let ((o (extract (extract h 8) 4)))
                    (module-addr x (extract o 1) (extract o 2) nil))
                  nil)))
      (if (null? ms)
          (captors-from n d env 0 -1 nil)
          (let ((k (meant-from n d env (extract (car ms) 1) (extract (car ms) 2) 0)))
            (ints-but k (captors-from n d env 0 k nil)))))))
;; The binder `n` means in `env`, from its `from`th level, in the items of module `m` at path
;; `mp`: the innermost of the module's items or around the module; -1 if none.
(define meant-from (->* (symbol bool env addr syn int) int)
  (lambda (n d env mp m from)
    (let ((l (env-lookup env n d from binder-name)))
      (case (extract l 1)
        ((0) (let ((p (reverse (node-path (extract l 2)))))
               (if (or (not (addr-prefix? mp p)) (own-item? m (list-tail-of p (addr-len mp 0))))
                   (extract l 2)
                   (meant-from n d env mp m (extract l 3)))))
        ((1) (meant-from n d env mp m (extract l 3)))
        (else -1)))))
(define addr-prefix? (->* (addr addr) bool)
  (lambda (p q)
    (or (null? p) (and (not (null? q)) (eq? (car p) (car q)) (addr-prefix? (cdr p) (cdr q))))))
(define addr-len (->* (addr int) int)
  (lambda (p k) (if (null? p) k (addr-len (cdr p) (+ k 1)))))
;; The `module` at `a`..`b` in `s`, its path from it, `rev` reversed, and itself, in a list of one.
(define module-addr (->* (syn int int addr) (listof (tupleof addr syn) acyclic))
  (lambda (s a b rev)
    (tagcase s
      (lst (items d a2 b2 y)
        (if (and (= a2 a) (= b2 b) (string=? (head-name-of s) "module"))
            (list (tuple (reverse rev) s))
            (module-addr-each items a b rev)))
      (dotted (items t d a2 b2 y) (module-addr-each items a b rev))
      (else y nil))))
(define module-addr-each (->* (syns-a int int addr) (listof (tupleof addr syn) acyclic))
  (lambda (xs a b rev)
    (if (null? xs)
        nil
        (let ((r (module-addr (car xs) a b (cons #t rev))))
          (if (null? r) (module-addr-each (cdr xs) a b (cons #f rev)) r)))))
;; Whether path `p`, from module `s`, outermost step first, is the name one of its items binds, a
;; `hide`'s within (`hygiene.rs`'s `own_item`).
(define own-item? (->* (syn addr) bool)
  (lambda (s p)
    (let ((items (tagcase s (lst (xs d a b y) xs) (else y nil))) (k (cdrs-of p 0)))
      (if (or (= k 0) (null? (list-tail-of p k)) (>= k (len items)))
          #f
          (let* ((next (nth items k)) (rest (list-tail-of p (+ k 1))) (j (cdrs-of rest 0))
                 (h0 (head-name-of next))
                 (h (if (and (> (string-length h0) 6) (string=? (substring h0 0 6) "#%fx::"))
                        (substring h0 6 (string-length h0))
                        h0)))
            (cond ((string=? h "hide") (own-item? next rest))
                  ((or (string=? h "define") (string=? h "define*"))
                   (and (= j 1) (= (addr-len rest 0) 2)))
                  ((string=? h "define-rec")
                   (and (>= j 1) (= (addr-len rest 0) (+ j 2)) (car (list-tail-of rest (+ j 1)))))
                  (else #t)))))))
(define ints-but (->* (int ints) ints)
  (lambda (k ks)
    (cond ((null? ks) nil) ((= k (car ks)) (cdr ks)) (else (cons (car ks) (ints-but k (cdr ks)))))))
;; Each of `cs` noted, as `captor-noted` notes one; none, -1.
(define captors-noted (->* (fails ints ints string bool syn syn ints) ints)
  (lambda (fail cs top base inst s x out)
    (if (null? cs)
        out
        (captors-noted fail (cdr cs) top base inst s x
                       (captor-noted fail (car cs) top base inst s x out)))))
;; The binders at a use that would capture the instance `h` names (kind 3):
;; a path's first name's (`module-root`).
(define inst-captors (->* (def-env env) ints)
  (lambda (h env) (captors-from (module-root (extract h 2)) #f env 0 -1 nil)))
;; Whether alias `base`, written as `free` says, names the instance a file's
;; macro is defined in, `h` (kind 3): one of its values, `(with lib name)`,
;; or `lib` as a type's module, `(select lib T)` (`act-instance-type`).
(define instance-named? (->* (string int def-env) bool)
  (lambda (base free h)
    (and (= (extract h 1) 3)
         (or (and (= free 0) (name-in? (§string->symbol base) (extract h 3)))
             (and (= free 0) (name-in? (§string->symbol base) (extract h 6)))
             (and (= free 1) (string=? base (§symbol->string (extract h 2))))))))
;; Binder `c` (`captor-of`'s) onto `cs`, if it captures `base`, which a
;; module file's own macro introduces at `s`, or the instance an imported
;; macro names, if `inst`, in form `s`: not if it is none, or one of `top`;
;; refused where a module's names come first, which may give it, or where it
;; is a `module`'s item in form `x`, which its name labels.
(define captor-noted (->* (fails int ints string bool syn syn ints) ints)
  (lambda (fail c top base inst s x cs)
    (cond ((= c -1) cs)
          ((and (>= c 0) (not (int-in? c top)) (module-item-named? x (reverse (node-path c))))
           (begin (fail-at fail (string-append "`" base "`, which an expansion here names as its "
                                               "macro has it, is an item of a `module` around the "
                                               "use, whose name is what the module gives, which "
                                               "renaming would change: not yet")
                           s)
                  cs))
          ((= c -2)
           (begin (fail-at fail (string-append "`" base
                                               (if inst
                                                   "`, the instance an imported macro names, "
                                                   "`, which a macro of this file names, ")
                                               "where a `with` or `include` around its use may "
                                               "give it: not yet")
                           s)
                  cs))
          ((or (int-in? c top) (int-in? c cs)) cs)
          (else (cons c cs)))))
;; Whether path `p`, in `s`, outermost step first, is a `(module …)`'s item's but in a value's
;; expression, `(define x [T] e)`'s `e`, a `hide`'s items the module's (`hygiene.rs`'s
;; `module_item_named`).
(define module-item-named? (->* (syn addr) bool)
  (lambda (s p)
    (let ((items (tagcase s (lst (xs d a b y) xs) (else y nil))) (k (cdrs-of p 0)))
      (cond ((or (null? items) (null? (list-tail-of p k)) (>= k (len items))) #f)
            ((or (= k 0) (not (or (string=? (head-name-of s) "module")
                                  (string=? (head-name-of s) "hide"))))
             (module-item-named? (nth items k) (list-tail-of p (+ k 1))))
            (else (item-named? (nth items k) (list-tail-of p (+ k 1))))))))
;; Whether path `p` in item `s` of a module is its but in a value's expression.
(define item-named? (->* (syn addr) bool)
  (lambda (s p)
    (let* ((h (head-name-of s)) (items (tagcase s (lst (xs d a b y) xs) (else y nil)))
           (j (cdrs-of p 0)))
      (cond ((string=? h "hide") (module-item-named? s p))
            ((and (or (string=? h "define") (string=? h "define*")) (>= j 2)
                  (not (null? (list-tail-of p j))) (< j (len items)))
             (module-item-named? (nth items j) (list-tail-of p (+ j 1))))
            (else #t)))))
(define head-name-of (->* (syn) string)
  (lambda (s)
    (let ((items (tagcase s (lst (xs d a b y) xs) (else y nil))))
      (if (and (not (null? items)) (syn-symbol? (car items))) (syn-name (car items)) ""))))
(define cdrs-of (->* (addr int) int)
  (lambda (p k) (if (or (null? p) (car p)) k (cdrs-of (cdr p) (+ k 1)))))
(define list-tail-of (->* (addr int) addr)
  (lambda (p k) (if (= k 0) p (list-tail-of (cdr p) (- k 1)))))
(define int-in? (->* (int ints) bool)
  (lambda (k ks) (and (not (null? ks)) (or (= k (car ks)) (int-in? k (cdr ks))))))
;; The binder `n` (a description's if `d`) refers to in `env`, innermost
;; first: -1 if none; -2 if a module's names come first, which may have it:
;; not one whose shape is known and gives no value `n` (`TODO.md` §341, 5, C).
(define captor-of (->* (symbol bool env) int)
  (lambda (n d env) (captor-from n d env 0)))
;; Every binder `n` refers to in `env` onto `out`, to `keep` if it is one, -2 last if a module's
;; names come before one, which may have it.
(define captors-from (->* (symbol bool env int int ints) ints)
  (lambda (n d env from keep out)
    (let ((l (env-lookup env n d from binder-name)))
      (case (extract l 1)
        ((0) (if (= (extract l 2) keep)
                 (cons keep out)
                 (captors-from n d env (extract l 3) keep (cons (extract l 2) out))))
        ((1) (let ((m (node-syn (extract l 2))))
               (if (and (not d) (known-at? m) (not (gives-at? m n)))
                   (captors-from n d env (extract l 3) keep out)
                   (cons -2 out))))
        (else out)))))
(define captor-from (->* (symbol bool env int) int)
  (lambda (n d env from)
    (let ((l (env-lookup env n d from binder-name)))
      (case (extract l 1)
        ((0) (extract l 2))
        ((1) (let ((m (node-syn (extract l 2))))
               (if (and (not d) (known-at? m) (not (gives-at? m n)))
                   (captor-from n d env (extract l 3))
                   -2)))
        (else -1)))))
;; The binders a form's definitions bind (its root `root`'s export).
(define root-binders (->* (fails int syn) ints)
  (lambda (fail root x)
    (tagcase (node-kids root)
      (k-form (f)
        (let ((ex (node-export f)))
          (if (null? ex) nil (levels-binders (exported fail ex x)))))
      (else y nil))))
(define levels-binders (->* (levels) ints)
  (lambda (ls)
    (if (null? ls)
        nil
        (append (tagcase (car ls) (lv-rib (as) (atms-binders as)) (else y nil))
                (levels-binders (cdr ls))))))
(define atms-binders (->* (atms) ints)
  (lambda (as)
    (if (null? as)
        nil
        (append (tagcase (car as) (atm-lit (b d) (list b)) (else y nil))
                (atms-binders (cdr as))))))
;; Each captor, `cs`, with its fresh name, `§x~K.N`: spelled apart from a
;; template's fresh names, which another count makes (`captor-tag`).
(define-type captors (listof (tupleof int symbol) acyclic))
(define captors-named (->* (ints captors tagger) captors)
  (lambda (cs out tag)
    (if (null? cs)
        out
        (tagcase (node-kids (car cs))
          (k-binder (n e)
            (captors-named (cdr cs)
                           (cons (tuple (car cs)
                                        (§string->symbol
                                         (string-append "§" (§symbol->string n) "~" (tag))))
                                 out)
                           tag))
          (else y (captors-named (cdr cs) out tag))))))
;; Each captor of `fresh` written as its fresh name, onto `out`.
(define binders-renamed (->* (captors parts) parts)
  (lambda (fresh out)
    (if (null? fresh)
        out
        (binders-renamed (cdr fresh)
                         (cons (tuple (node-path (extract (car fresh) 1))
                                      (renamed-at (extract (car fresh) 2)
                                                  (node-syn (extract (car fresh) 1))))
                               out)))))
;; Each reference `fs` reaches to a captor of `fresh`, written as its fresh
;; name, onto `out`.
(define captors-renamed (->* (found captors parts) parts)
  (lambda (fs fresh out)
    (if (or (null? fs) (null? fresh))
        out
        (captors-renamed
          (cdr fs) fresh
          (let ((at (extract (car fs) 1)))
            (tagcase (node-kids at)
              (k-ref (n d free)
                (let ((f (if (string=? (alias-base (§symbol->string n)) "")
                             (captor-name (captor-of n d (extract (car fs) 2)) fresh)
                             nil)))
                  (if (null? f)
                      out
                      (cons (tuple (node-path at) (renamed-at (car f) (node-syn at))) out))))
              (else y out)))))))
(define captor-name (->* (int captors) (listof symbol acyclic))
  (lambda (b fresh)
    (cond ((null? fresh) nil)
          ((= b (extract (car fresh) 1)) (list (extract (car fresh) 2)))
          (else (captor-name b (cdr fresh))))))
(define renamed-at (->* (symbol syn) syn)
  (lambda (n s)
    (let ((ab (syn-span s))) (mk-symbol (§symbol->string n) (extract ab 1) (extract ab 2)))))
;; Alias `base`, of a description's if `d`, written as `free` says (0 a
;; value, 1 qualified, 2 as written, 3 a `with`'s module) where its macro
;; is defined, `h`, at `s`'s place (`macros/hygiene.rs`'s `top_made`).
(define alias-written (->* (fails string bool int def-env syn) syn)
  (lambda (fail base d free h s)
    (let* ((ab (syn-span s)) (a (extract ab 1)) (b (extract ab 2))
           (with-of (lambda ((m string))
                      (mk-list (list (mk-symbol "with" a b) (module-named m a b)
                                     (mk-symbol base a b))
                               a b))))
      (case (extract h 1)
        ((0)
          (cond ((or (= free 0) (and (= free 3) (not d))) (with-of "#%toplevel"))
                ((= free 2) (mk-symbol base a b))
                (else (mk-symbol (string-append "#%toplevel:" base) a b))))
        ((2 5) (mk-symbol base a b))
        ;; A `module`'s macro where the module is opened: a value it shows through the path the
        ;; use came by, else the top-level module, `(with P x)`, a description `(select P t)`; one
        ;; its frame holds, through its frame, a description by its alias; one it hides otherwise,
        ;; or a name bound around it, refused; any other the top level's (`macros/hygiene.rs`'s).
        ((4)
          (let* ((x (§string->symbol base)) (m (§symbol->string (extract h 2))) (more (extract h 8))
                 (dm (desc-member? base free d h)) (vm (member-named? base free d h))
                 (fr (if dm (desc-framed-by base h) (framed-by base h)))
                 (made (lambda ((p syn))
                         (mk-list (list (mk-symbol (if dm "select" "with") a b) p
                                        (mk-symbol (if (and dm (not (null? fr)))
                                                       (string-append "%ft:" base)
                                                       base)
                                                   a b))
                                  a b)))
                 (refused (lambda ((why string))
                            (begin (fail-at fail (string-append "`" base "`, which a macro of a "
                                                                "`module` names, " why)
                                            s)
                                   s))))
            (cond ((and (or vm dm) (opened? h))
                   (made (if (null? (opened-names h))
                             (path-from (module-named "#%opened" a b) fr a b)
                             (opened-path (append (opened-names h) fr) a b))))
                  ((or vm dm)
                   (if (symbol=? (extract h 2) '-)
                       (refused "where its use came by no module opened: not yet")
                       (made (path-from (module-named m a b) fr a b))))
                  ((= free 2) (mk-symbol base a b))
                  ((and (not d) (name-in? x (extract h 6)))
                   (begin (fail-at fail (string-append "`" base "`, which a macro of a `module` "
                                                       "names, is hidden in that module: not "
                                                       "where the macro is used outside it")
                                   s)
                          s))
                  ((and d (name-in? x (extract h 7)))
                   (begin (fail-at fail (string-append "`" base "`, a description of a `module`'s,"
                                                       " which a macro of it names: not yet where "
                                                       "the macro is used outside it")
                                   s)
                          s))
                  ((name-in? x (if d (extract more 2) (extract more 1)))
                   (refused (string-append "is bound around the module: not yet where the macro "
                                           "is used outside it")))
                  ((extract more 3)
                   (refused (string-append "where a `with` or `include` around the module may "
                                           "give it: not yet where the macro is used outside it")))
                  ((or (= free 0) (and (= free 3) (not d))) (with-of "#%toplevel"))
                  (else (mk-symbol (string-append "#%toplevel:" base) a b)))))
        (else
          (cond ((and (= free 0) (name-in? (§string->symbol base) (extract h 3)))
                 (with-of (§symbol->string (extract h 2))))
                ;; One of its frame's, through its frame (`TODO.md` §300).
                ((and (= free 0) (name-in? (§string->symbol base) (extract h 6)))
                 (mk-list (list (mk-symbol "with" a b)
                                (mk-list (list (mk-symbol "with" a b)
                                               (module-named (§symbol->string (extract h 2)) a b)
                                               (mk-symbol (§symbol->string (extract h 5)) a b))
                                         a b)
                                (mk-symbol base a b))
                          a b))
                ((instance-named? base free h) (module-named base a b))
                ((= free 0) (with-of "#%fx"))
                ((= free 2) (mk-symbol base a b))
                ;; A file's macro writes its descriptions through its module
                ;; whole (`act-module-type`).
                (else
                 (begin (fail-at fail (string-append "`" base "`: a file's macro's description "
                                                     "named apart from its module, not yet")
                                 s)
                        s))))))))
;; A module, path `ns` (`opened`'s), as an expression at `a`..`b`: `(with (with a b) c)`.
(define opened-path (->* (names int int) syn)
  (lambda (ns a b) (path-from (module-named (§symbol->string (car ns)) a b) (cdr ns) a b)))
(define path-from (->* (syn names int int) syn)
  (lambda (m ns a b)
    (if (null? ns)
        m
        (path-from (mk-list (list (mk-symbol "with" a b) m
                                  (mk-symbol (§symbol->string (car ns)) a b))
                            a b)
                   (cdr ns) a b))))
;; The one checker's assumption about a macro a template defines (`m-from-def`, step 2f),
;; confirmed unless `FIXPT_MACRO_CONFIRM=0` (`hygiene.rs`'s): alias `n`, of base `base`, an alias
;; of an alias, a name an expansion wrote into the macro it defines, is read where the macro that
;; wrote it is defined, which is where the macro it defined is, `h`.
(define confirmed! (->* (fails symbol string def-env def-envs syn) unit)
  (lambda (fail n base h hs s)
    (let ((first (alias-first (§symbol->string n))))
      (if (and (string=? (%macros:limit "CONFIRM") "=1") (not (string=? first ""))
               (not (string=? first (alias-made (§symbol->string n))))
               (not (same-place? h (def-env-of first hs))))
          (fail-at fail (string-append "`" base "`, which an expansion wrote into a macro it "
                                       "defines, would be read where that macro is defined, not "
                                       "where the macro that wrote it is: the definition-site "
                                       "assumption fails (`FIXPT_MACRO_CONFIRM=0` turns this "
                                       "check off)")
                   s)
          #u))))
;; `FIXPT_MACRO_CONFIRM` read, once a form with aliases, a value that is none refused at `x`, as
;; `hygiene.rs` reads it.
(define confirm-read (->* (fails syn) unit)
  (lambda (fail x)
    (let ((a (%macros:limit "CONFIRM")))
      (if (char=? (string-ref a 0) #\=) #u (fail-at fail (substring a 1 (string-length a)) x)))))
;; Where macros are defined, told apart as `hygiene.rs`'s `place_of` tells them: the top level,
;; within, a module's inside, each one place; a file by its hidden global, a module by its tag.
(define same-place? (->* (def-env def-env) bool)
  (lambda (g h)
    (and (= (extract g 1) (extract h 1))
         (cond ((or (= (extract g 1) 1) (= (extract g 1) 3))
                (symbol=? (extract g 2) (extract h 2)))
               ((= (extract g 1) 4) (symbol=? (extract g 5) (extract h 5)))
               (else #t)))))
;; The tag of the expansion that first made alias `x`, its innermost `%~T:`'s `T`; else "".
(define alias-first (->* (string) string)
  (lambda (x)
    (let ((k (alias-made x)))
      (if (string=? k "")
          ""
          (let ((inner (alias-first (substring x (+ 3 (string-length k)) (string-length x)))))
            (if (string=? inner "") k inner))))))
;; Where the expansion of tag `k` had its macro defined, of `hs`: the top
;; level if none is said.
(define def-env-of (->* (string def-envs) def-env)
  (lambda (k hs)
    (cond ((null? hs) (def-env-top))
          ((string=? k (extract (car hs) 1)) (extract (car hs) 2))
          (else (def-env-of k (cdr hs))))))
;; The tag of the expansion that made alias `x`, its outermost `%~T:`'s
;; `T`; else "".
(define alias-made (->* (string) string)
  (lambda (x)
    (let ((c (if (and (> (string-length x) 2) (string=? (substring x 0 2) "%~"))
                 (digits-end x 2)
                 -1)))
      (if (and (> c 2) (< c (string-length x)) (char=? (string-ref x c) #\:))
          (substring x 2 c)
          ""))))
;; Whether a binder in `env` binds `n`, a description's if `d`.
(define bound-in? (->* (symbol bool env) bool)
  (lambda (n d env) (bound-from? n d env 0)))
;; The same, looked for from place `from`, past each module's names.
(define bound-from? (->* (symbol bool env int) bool)
  (lambda (n d env from)
    (let ((l (env-lookup env n d from binder-name)))
      (case (extract l 1) ((0) #t) ((1) (bound-from? n d env (extract l 3))) (else #f)))))
;; Each alias an expansion defined at the top level, a description's if
;; marked: a name of its own wherever later forms name it.
(define aliases-defined (ref (listof (tupleof symbol bool) acyclic) rs) (new nil))
(define alias-defined? (->* (symbol bool) bool)
  (lambda (n d) (alias-defined-in? n d (get aliases-defined))))
(define alias-defined-in? (->* (symbol bool (listof (tupleof symbol bool) acyclic)) bool)
  (lambda (n d xs)
    (and (not (null? xs))
         (or (and (symbol=? n (extract (car xs) 1)) (eq? d (extract (car xs) 2)))
             (alias-defined-in? n d (cdr xs))))))
;; The aliases form `x`'s definitions (its root `root`'s export) bind, noted.
(define aliases-defined-in (->* (fails int syn) unit)
  (lambda (fail root x)
    (tagcase (node-kids root)
      (k-form (f)
        (let ((ex (node-export f)))
          (if (null? ex) #u (aliases-noted (exported fail ex x)))))
      (else y #u))))
(define aliases-noted (->* (levels) unit)
  (lambda (ls)
    (if (null? ls)
        #u
        (begin
          (tagcase (car ls) (lv-rib (as) (atms-aliases-noted as)) (else y #u))
          (aliases-noted (cdr ls))))))
(define atms-aliases-noted (->* (atms) unit)
  (lambda (as)
    (if (null? as)
        #u
        (begin
          (tagcase (car as)
            (atm-lit (b d)
              (tagcase (node-kids b)
                (k-binder (n e)
                  (if (string=? (alias-base (§symbol->string n)) "")
                      #u
                      (set aliases-defined (cons (tuple n d) (get aliases-defined)))))
                (else y #u)))
            (else y #u))
          (atms-aliases-noted (cdr as))))))
;; `s`, at `path` (innermost step first, as a walk's), each part of `ws` at
;; its path written so.
(define with-parts (->* (syn addr (listof (tupleof addr syn) acyclic)) syn)
  (lambda (s path ws) (parts-under s (parts-from-top ws))))
;; `ws`, each its path outermost step first (`writings-from-top`).
(define parts-from-top (->* (parts) parts)
  (lambda (ws)
    (if (null? ws)
        nil
        (cons (tuple (the addr (reverse (extract (car ws) 1))) (extract (car ws) 2))
              (parts-from-top (cdr ws))))))
;; `s` with each of `ws`, under it by the steps left of each, put in place:
;; itself where none is; each step taken once (`written-under`).
(define parts-under (->* (syn parts) syn)
  (lambda (s ws)
    (let ((w (part-at nil ws)))
      (cond ((not (null? w)) (car w))
            ((null? ws) s)
            (else
             (tagcase s
               (lst (items d a b x)
                 (let ((xs (parts-items items ws))) (lst xs (syn-datums xs) a b x)))
               (dotted (items t d a b x)
                 (let ((xs (parts-items items ws)))
                   (dotted xs (parts-under t (parts-past ws (len items))) (syn-datums xs) a b x)))
               (else y s)))))))
(define parts-items (->* (syns-a parts) syns-a)
  (lambda (xs ws)
    (if (null? xs)
        nil
        (cons (parts-under (car xs) (part-step ws #t)) (parts-items (cdr xs) (part-step ws #f))))))
;; Those of `ws` whose next step is `step`, past it; past `k` cdrs.
(define part-step (->* (parts bool) parts)
  (lambda (ws step)
    (cond ((null? ws) nil)
          ((let ((p (extract (car ws) 1))) (and (not (null? p)) (eq? (car p) step)))
           (cons (tuple (cdr (extract (car ws) 1)) (extract (car ws) 2)) (part-step (cdr ws) step)))
          (else (part-step (cdr ws) step)))))
(define parts-past (->* (parts int) parts)
  (lambda (ws k) (if (= k 0) ws (parts-past (part-step ws #f) (- k 1)))))
(define part-at (->* (addr parts) (listof syn acyclic))
  (lambda (p ws)
    (cond ((null? ws) nil)
          ((addr=? p (extract (car ws) 1)) (list (extract (car ws) 2)))
          (else (part-at p (cdr ws))))))
;; `x`'s name as where its alias's macro was defined, if it is an alias
;; (`%~K.N:x`): every `%~K.N:` taken off; else "" (`macros-procedural.fx`'s).
(define alias-base (->* (string) string)
  (lambda (n) (alias-base-from n #f)))
(define alias-base-from (->* (string bool) string)
  (lambda (n any)
    (let ((c (if (and (> (string-length n) 2) (string=? (substring n 0 2) "%~"))
                 (digits-end n 2)
                 -1)))
      (if (and (> c 2) (< c (string-length n)) (char=? (string-ref n c) #\:))
          (alias-base-from (substring n (+ c 1) (string-length n)) #t)
          (if any n "")))))
(define digits-end (->* (string int) int)
  (lambda (s i)
    (if (and (< i (string-length s)) (tag-char? (string-ref s i))) (digits-end s (+ i 1)) i)))
