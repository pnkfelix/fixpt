;;; One checker for macros, step 2a (`docs/research/macros-one-checker.md`): a clause's pattern
;;; variables' types as FX-26 types over worlds, under the user's decision A (2026-12-17), as the
;;; Rust expander's `macros/worlds.rs` has them, which says why; the same text, character for
;;; character (`tests/macros_both.rs`). Each distinct environment the signature declares around a
;;; pattern variable is a world, `w0` the use's; each binder of the use bound on one edge between
;;; two, its type `(binder from to)`. Read-only: reported where `FIXPT_MACRO_WORLDS=1`, never
;;; refusing a macro. Part of the expander: loaded by `macros-align.fx`, loading
;;; `macros-nodes.fx`, which this file gives on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define nodes-module ((proj (load-module "fx26:macros-nodes.fx") rs re rm rc rp)))
(define types-module (with nodes-module types-module))
(import types-module leaf-name s-expr s-bvar s-id s-data s-type s-label s-nil s-leaf s-literal
        s-pair s-import s-export s-mark s-mu s-var s-many s-union s-typed s-lambda s-defn s-dvar
        s-kind s-item s-rules atm-var atm-rib-of atm-lit (type sty stys atm atms))
(import nodes-module lv-rib lv-cage lv-earlier lv-shape (type level levels pinfo pvars strings))

;; The worlds of the clause being translated: each an environment, outermost level first, world
;; `k` the `k`th (`w0` the use's, none); each binder of the use and the worlds it is bound
;; between, the latest first; how many worlds a level of several binders has made, each after
;; the first chained after the one before, numbered from 1000000; the parts' families, by their
;; shapes' texts, in order; and why the clause is not translated, the first reason found ("" if
;; none is).
(define w-envs (ref (listof levels acyclic) rs) (new nil))
(define w-bound (ref (listof (tupleof symbol int int) acyclic) rs) (new nil))
(define w-extra (ref int rs) (new 0))
(define w-families (ref strings rs) (new nil))
(define w-why (ref string rs) (new ""))
(define why! (->* (string) unit)
  (lambda (s) (if (string=? (get w-why) "") (set w-why s) #u)))
(define ok? (->* () bool) (lambda () (string=? (get w-why) "")))

(define atm=? (->* (atm atm) bool)
  (lambda (a b)
    (tagcase a
      (atm-var (s d k)
        (tagcase b (atm-var (t e j) (and (symbol=? s t) (eq? d e) (= k j))) (else y #f)))
      (atm-rib-of (s) (tagcase b (atm-rib-of (t) (symbol=? s t)) (else y #f)))
      (atm-lit (n d) (tagcase b (atm-lit (m e) (and (= n m) (eq? d e))) (else y #f))))))
(define atms=? (->* (atms atms) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else (and (atm=? (car a) (car b)) (atms=? (cdr a) (cdr b)))))))
(define level=? (->* (level level) bool)
  (lambda (a b)
    (tagcase a
      (lv-rib (x) (tagcase b (lv-rib (y) (atms=? x y)) (else z #f)))
      (lv-cage (x) (tagcase b (lv-cage (y) (symbol=? x y)) (else z #f)))
      (lv-earlier (x) (tagcase b (lv-earlier (y) (atms=? x y)) (else z #f)))
      (lv-shape (x) (tagcase b (lv-shape (y) (= x y)) (else z #f))))))
(define levels=? (->* (levels levels) bool)
  (lambda (a b)
    (cond ((null? a) (null? b))
          ((null? b) #f)
          (else (and (level=? (car a) (car b)) (levels=? (cdr a) (cdr b)))))))
;; The world of environment `e`, among `es` from world `k` on; -1 if none is.
(define env-index (->* (levels (listof levels acyclic) int) int)
  (lambda (e es k)
    (cond ((null? es) -1) ((levels=? e (car es)) k) (else (env-index e (cdr es) (+ k 1))))))
(define count-envs (->* ((listof levels acyclic)) int)
  (lambda (es) (if (null? es) 0 (+ 1 (count-envs (cdr es))))))

;; What binds binder `s`: its worlds, in a list of one; none if nothing does yet.
(define bound-of (->* (symbol (listof (tupleof symbol int int) acyclic))
                      (listof (tupleof int int) acyclic))
  (lambda (s bs)
    (cond ((null? bs) nil)
          ((symbol=? s (extract (car bs) 1))
           (list (tuple (extract (car bs) 2) (extract (car bs) 3))))
          (else (bound-of s (cdr bs))))))
(define bind! (->* (symbol int int) unit)
  (lambda (s from to) (set w-bound (cons (tuple s from to) (get w-bound)))))
(define chained! (->* () int)
  (lambda () (begin (set w-extra (+ (get w-extra) 1)) (+ 1000000 (get w-extra)))))
(define world-name (->* (int) string)
  (lambda (w)
    (if (>= w 1000000)
        (string-append "v" (int->string (- w 1000000)))
        (string-append "w" (int->string w)))))

;; The world of environment `env` (innermost first, as declared), made with every world outside
;; it if new; 0 once a reason not to translate is found.
(define world-of (->* (levels) int)
  (lambda (env) (worlds-down (the levels (reverse env)) nil 0)))
(define worlds-down (->* (levels levels int) int)
  (lambda (rest prefix at)
    (if (or (null? rest) (not (ok?)))
        at
        (let* ((p (append prefix (the levels (list (car rest)))))
               (found (env-index p (get w-envs) 0)))
          (if (>= found 0)
              (worlds-down (cdr rest) p found)
              (let ((w (count-envs (get w-envs))))
                (begin (set w-envs (append (get w-envs) (the (listof levels acyclic) (list p))))
                       (edge! at w (car rest))
                       (worlds-down (cdr rest) p w))))))))
;; What the level from world `from` to world `to` binds. A binder in both namespaces (a place, a
;; description and a value of it) is one binding: each name once, as first found.
(define edge! (->* (int int level) unit)
  (lambda (from to lv)
    (tagcase lv
      (lv-rib (as)
        (if (any-lit? as)
            (why! "a template's own binder in a declared environment")
            (chain! (once (atm-syms as) nil) from to)))
      (lv-cage (s) (chain! (list s) from to))
      (lv-earlier (as) (why! "what earlier repetitions bound: not yet"))
      (lv-shape (n) (why! "a module's names (`with`, `include`): not yet")))))
(define any-lit? (->* (atms) bool)
  (lambda (as)
    (and (not (null? as))
         (or (tagcase (car as) (atm-lit (n d) #t) (else y #f)) (any-lit? (cdr as))))))
(define atm-syms (->* (atms) (listof symbol acyclic))
  (lambda (as)
    (if (null? as)
        nil
        (cons (tagcase (car as) (atm-var (s d k) s) (atm-rib-of (s) s) (else y 'none))
              (atm-syms (cdr as))))))
(define once (->* ((listof symbol acyclic) (listof symbol acyclic)) (listof symbol acyclic))
  (lambda (ss seen)
    (cond ((null? ss) (reverse seen))
          ((sym-in? (car ss) seen) (once (cdr ss) seen))
          (else (once (cdr ss) (cons (car ss) seen))))))
(define sym-in? (->* (symbol (listof symbol acyclic)) bool)
  (lambda (s ss) (and (not (null? ss)) (or (symbol=? s (car ss)) (sym-in? s (cdr ss))))))
;; Binders `ss` of one level, from world `at` to `to`: each after the one before.
(define chain! (->* ((listof symbol acyclic) int int) unit)
  (lambda (ss at to)
    (if (null? ss)
        #u
        (let* ((next (if (null? (cdr ss)) to (chained!))) (b (bound-of (car ss) (get w-bound))))
          (if (and (not (null? b))
                   (not (and (= (extract (car b) 1) at) (= (extract (car b) 2) next))))
              (why! (string-append "`" (symbol->string (car ss)) "` is bound at two places of "
                                   "the declared environments"))
              (begin (bind! (car ss) at next) (chain! (cdr ss) next to)))))))

;; Every world named, the use's first, then the chained ones in order.
(define all-worlds (->* () strings)
  (lambda ()
    (append (named-below (- (count-envs (get w-envs)) 1) nil)
            (names-of (sorted-ints (chained-of (get w-bound)) nil)))))
;; Worlds `k` and those before it named, onto `out`.
(define named-below (->* (int strings) strings)
  (lambda (k out) (if (< k 0) out (named-below (- k 1) (cons (world-name k) out)))))
(define names-of (->* ((listof int acyclic)) strings)
  (lambda (ws) (if (null? ws) nil (cons (world-name (car ws)) (names-of (cdr ws))))))
(define chained-of (->* ((listof (tupleof symbol int int) acyclic)) (listof int acyclic))
  (lambda (bs)
    (if (null? bs)
        nil
        (let ((f (extract (car bs) 2)) (t (extract (car bs) 3)) (rest (chained-of (cdr bs))))
          (cond ((and (>= f 1000000) (>= t 1000000)) (cons f (cons t rest)))
                ((>= f 1000000) (cons f rest))
                ((>= t 1000000) (cons t rest))
                (else rest))))))
;; Ints `xs` sorted onto `out`, each once.
(define sorted-ints (->* ((listof int acyclic) (listof int acyclic)) (listof int acyclic))
  (lambda (xs out) (if (null? xs) out (sorted-ints (cdr xs) (int-into (car xs) out)))))
(define int-into (->* (int (listof int acyclic)) (listof int acyclic))
  (lambda (x ys)
    (cond ((null? ys) (list x))
          ((< x (car ys)) (cons x ys))
          ((= x (car ys)) ys)
          (else (cons (car ys) (int-into x (cdr ys)))))))

;; A syntax type written out, canonically, as `sty_text` writes it: what names a part's family
;; until families are keyed by their graphs.
(define sty-text (->* (sty) string)
  (lambda (t)
    (tagcase t
      (s-expr () "expr") (s-lambda () "lambda") (s-bvar () "bvar") (s-id () "id")
      (s-data () "data") (s-type () "type") (s-label () "label") (s-dvar () "dvar")
      (s-kind () "kind") (s-defn () "defn") (s-rules () "rules") (s-item () "item")
      (s-nil () "()") (s-leaf (c) (leaf-name c))
      (s-literal (s) (string-append "(literal " (symbol->string s) ")"))
      (s-mark (s k) (string-append "(trailmark " (symbol->string s) ")"))
      (s-pair (a d) (string-append "(" (sty-text a) " . " (sty-text d) ")"))
      (s-import (s b) (string-append "(import " (sty-text s) ")"))
      (s-export (s b) (string-append "(export " (sty-text s) ")"))
      (s-mu (s r p) (string-append "(mu " (sty-text s) ")"))
      (s-var (n) (string-append "#" (int->string n)))
      (s-many (s) (string-append "(many " (sty-text s) ")"))
      (s-typed (s h) (string-append "(typed " (sty-text s) ")"))
      (s-union (ms) (string-append "(oneof " (spaced (texts ms)) ")")))))
(define texts (->* (stys) strings)
  (lambda (ms) (if (null? ms) nil (cons (sty-text (car ms)) (texts (cdr ms))))))
(define spaced (->* (strings) string)
  (lambda (ss)
    (cond ((null? ss) "")
          ((null? (cdr ss)) (car ss))
          (else (string-append (car ss) " " (spaced (cdr ss)))))))
(define unmany (->* (sty) sty)
  (lambda (t) (tagcase t (s-many (s) (unmany s)) (else y t))))
;; The family of shape text `x`: its number, made if new.
(define family (->* (string strings int) int)
  (lambda (x fs k)
    (cond ((null? fs) (begin (set w-families (append (get w-families) (list x))) k))
          ((string=? x (car fs)) k)
          (else (family x (cdr fs) (+ k 1))))))
(define shapes-said (->* (strings int) string)
  (lambda (fs k)
    (if (null? fs)
        ""
        (string-append " shape" (int->string k) " = " (car fs) (shapes-said (cdr fs) (+ k 1))))))

;; Pattern variable `n`'s type, of `info`, at world `w`; "" once a reason not to translate is
;; found.
(define pvar-type (->* (symbol pinfo int) string)
  (lambda (n info w)
    (let* ((core (unmany (extract info 1))) (depth (extract info 5)) (here (world-name w))
           (shown (string-append "`" (symbol->string n) "`"))
           (t (tagcase core
                (s-bvar () (binder-type n "binder" depth w))
                (s-dvar () (binder-type n "dbinder" depth w))
                (s-expr () (string-append "(code " here ")"))
                (s-lambda () (string-append "(lambda-code " here ")"))
                (s-id () (string-append "(ident " here ")"))
                (s-type () (string-append "(desc " here ")"))
                (s-label () "label") (s-kind () "kind") (s-data () "datum") (s-nil () "datum")
                (s-leaf (c) (leaf-name c)) (s-literal (s) "unit") (s-mark (s k) "unit")
                (s-defn () (string-append "(form " here " " here ")"))
                (s-rules ()
                  (begin (why! (string-append shown " is a transformer a template writes: "
                                              "not yet"))
                         ""))
                (s-item () (begin (why! (string-append shown " is a module's item: not yet")) ""))
                (s-typed (s h) (begin (why! (string-append shown " is a typed hole: not yet")) ""))
                (else y (part-type n core here))))
           (gathered (tagcase core (s-bvar () (> depth 0)) (s-dvar () (> depth 0)) (else y #f))))
      (listed t (if gathered (- depth 1) depth)))))
(define listed (->* (string int) string)
  (lambda (t k) (if (<= k 0) t (listed (string-append "(list-of " t ")") (- k 1)))))
;; A binder's type, of sort `sort`: one binder, or a list of them by ellipsis, one chain; bound
;; nowhere a part is, a world of its own after `w`.
(define binder-type (->* (symbol string int int) string)
  (lambda (n sort depth w)
    (let ((b (bound-of n (get w-bound))))
      (if (null? b)
          (let ((after (chained!)))
            (begin (bind! n w after)
                   (string-append "(" sort " " (world-name w) " " (world-name after) ")")))
          (string-append "(" sort (if (= depth 0) " " "s ") (world-name (extract (car b) 1)) " "
                         (world-name (extract (car b) 2)) ")")))))
;; A part of a compound shape: a family of its own, by its shape, at its world, and to the world
;; it exports to if it does.
(define part-type (->* (symbol sty string) string)
  (lambda (n core here)
    (let ((k (int->string (family (sty-text core) (get w-families) 0)))
          (b (bound-of n (get w-bound))))
      (if (null? b)
          (string-append "(shape" k " " here ")")
          (string-append "(shape" k " " (world-name (extract (car b) 1)) " "
                         (world-name (extract (car b) 2)) ")")))))

;; Pattern variables `ps`, each at its world of `ws`: their parameters, `(n T)`.
(define params-of (->* (pvars (listof int acyclic)) strings)
  (lambda (ps ws)
    (if (or (null? ps) (not (ok?)))
        nil
        (let* ((n (extract (car ps) 1)) (info (extract (car ps) 2))
               (t (if (null? (extract info 4))
                      (pvar-type n info (car ws))
                      (begin (why! (string-append "`" (symbol->string n) "` is a typed hole: "
                                                  "not yet"))
                             ""))))
          (if (ok?)
              (cons (string-append "(" (symbol->string n) " " t ")") (params-of (cdr ps) (cdr ws)))
              nil)))))
(define worlds-of (->* (pvars) (listof int acyclic))
  (lambda (ps)
    (if (null? ps)
        nil
        (let ((w (world-of (extract (extract (car ps) 2) 2))))
          (cons w (worlds-of (cdr ps)))))))
;; A clause's pattern variables `ps`, in the order its pattern has them, as `clause_worlds` says
;; them, and what a use makes (`defn`: 0 an expression, 1 definitions, 2 a description): its
;; type over the clause's worlds, or `not translated: ` and why, the first reason found.
(define clause-worlds (->* (pvars int) string)
  (lambda (ps defn)
    (begin
      (set w-envs (the (listof levels acyclic) (list nil))) (set w-bound nil) (set w-extra 0)
      (set w-families nil) (set w-why "")
      (let* ((ws (worlds-of ps)) (params (if (ok?) (params-of ps ws) nil)))
        (if (ok?)
            (string-append "(poly (" (spaced (worlds-said (all-worlds))) ") (subr pure ("
                           (spaced params) ") "
                           (cond ((= defn 1) "(form w0 w0)") ((= defn 2) "(desc w0)")
                                 (else "(code w0)"))
                           "))" (shapes-said (get w-families) 0))
            (string-append "not translated: " (get w-why)))))))
(define worlds-said (->* (strings) strings)
  (lambda (ws)
    (if (null? ws) nil (cons (string-append "(" (car ws) " world)") (worlds-said (cdr ws))))))
;; Clause of macro `name` reported, if `FIXPT_MACRO_WORLDS=1`, its pattern variables `ps`.
(define worlds-report! (->* (symbol pvars int) unit)
  (lambda (name ps defn)
    (if (string=? (%macros:limit "WORLDS") "=1")
        (%macros:worlds (string-append "worlds: `" (symbol->string name) "`: "
                                       (clause-worlds ps defn)))
        #u)))
