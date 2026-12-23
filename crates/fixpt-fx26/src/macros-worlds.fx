;;; One checker for macros, step 2a (`docs/research/macros-one-checker.md`): a clause's pattern
;;; variables' types as FX-26 types over worlds, under the user's decision A (2026-12-17), as the
;;; Rust expander's `macros/worlds.rs` has them, which says why; the same text, character for
;;; character (`tests/macros_both.rs`). Each distinct environment the signature declares around a
;;; pattern variable has a world, `w0` the use's, reached one binder at a time (a level is a
;;; telescope, 2026-12-18); each binder of the use bound on one edge between two, its type
;;; `(binder from to)`; what a definition exports first, its result the world after it. Read-only:
;;; reported where `FIXPT_MACRO_WORLDS=1`, never refusing a macro. Part of the expander: loaded by
;;; `macros-align.fx`, loading `macros-graph.fx` (families' keys), which gives on
;;; `macros-nodes.fx`, which this file gives on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define graph-module ((proj (load-module "fx26:macros-graph.fx") rs re rm rc rp)))
(import graph-module graph-key)
(define nodes-module (with graph-module nodes-module))
(define types-module (with nodes-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types (type syn))
(import types-module leaf-name s-expr s-bvar s-id s-data s-type s-label s-nil s-leaf s-literal
        s-pair s-import s-export s-mark s-mu s-var s-many s-union s-typed s-lambda s-defn s-dvar
        s-kind s-item s-rules atm-var atm-rib-of atm-lit (type sty stys atm atms))
(import nodes-module lv-rib lv-cage lv-earlier lv-shape (type level levels pinfo pvars strings))
(import types-module show-syn pure-hole? affine-kind?)
(import parser-module syn-symbol? syn-name syn-symbol len)
(import types-module proper-items kind-of)
(import nodes-module node-syn node-kids kid pvar? pvar-of repeated? k-desc k-pvar k-binder
        sorted-strings)

;; The worlds of the clause being translated: each but the use's, `w0`, a binder after the world
;; it is in, world `k` the `k`th, the latest first; each binder of the use and the worlds it is
;; bound between, the latest first; each binder's rank, by which a level's are ordered: what the
;; clause exports first, then the rest, each in the order the pattern has it; the parts' families,
;; by their shapes' texts, in order; and why the clause is not translated, the first reason found
;; ("" if none is).
(define-type syms (listof symbol acyclic))
(define w-edges (ref (listof (tupleof int symbol) acyclic) rs) (new nil))
(define w-count (ref int rs) (new 1))
(define w-bound (ref (listof (tupleof symbol int int) acyclic) rs) (new nil))
(define w-rank (ref (listof (tupleof symbol int) acyclic) rs) (new nil))
(define-type families (listof (tupleof string sty) acyclic))
(define w-families (ref families rs) (new nil))
(define w-why (ref string rs) (new ""))
;; The use's descriptions, and whether what their `poly`s bind around a part is left out (a
;; constructor's) or said not yet (a clause's); those a constructor's part left out
;; (`worlds.rs`'s `Worlds`).
(define w-descs (ref syms rs) (new nil))
(define w-constructor (ref bool rs) (new #f))
(define w-skipped (ref syms rs) (new nil))
;; Whether the reason is a binder bound at two places (`member-worlds` tries again).
(define w-twice (ref bool rs) (new #f))
;; Its pattern variables placed once at most (no `many`, and an expression may be in them), each
;; with how many ellipses its pattern has it under (`worlds.rs`'s `Said::affine`).
(define w-affine (ref (listof (tupleof string int) acyclic) rs) (new nil))
(define affines-of (->* (pvars) (listof (tupleof string int) acyclic))
  (lambda (ps)
    (cond ((null? ps) nil)
          ((let ((info (extract (car ps) 2)))
             (and (not (extract info 3)) (not (pure-hole? (extract info 4)))
                  (affine-kind? (extract info 1))))
           (cons (tuple (symbol->string (extract (car ps) 1)) (extract (extract (car ps) 2) 5))
                 (affines-of (cdr ps))))
          (else (affines-of (cdr ps))))))
;; The places among the binders (`letrena`'s; `worlds.rs`'s `places_in`): each a name a rib of a
;; declared environment binds in both namespaces, a description and a value of it.
(define w-places (ref syms rs) (new nil))
(define places-of (->* (pvars groups declareds) syms)
  (lambda (ps gs declared)
    (let ((out (places-in-groups gs (places-in-pvars ps nil))))
      (if (null? declared)
          out
          (places-in-atms (extract (car declared) 1) (extract (car declared) 1) out)))))
(define places-in-pvars (->* (pvars syms) syms)
  (lambda (ps out)
    (if (null? ps)
        out
        (places-in-pvars (cdr ps) (places-in-levels (extract (extract (car ps) 2) 2) out)))))
(define places-in-groups (->* (groups syms) syms)
  (lambda (gs out)
    (if (null? gs) out (places-in-groups (cdr gs) (places-in-levels (extract (car gs) 2) out)))))
(define places-in-levels (->* (levels syms) syms)
  (lambda (ls out)
    (if (null? ls)
        out
        (places-in-levels
         (cdr ls) (tagcase (car ls) (lv-rib (as) (places-in-atms as as out)) (else y out))))))
(define places-in-atms (->* (atms atms syms) syms)
  (lambda (as all out)
    (if (null? as)
        out
        (places-in-atms (cdr as) all
                        (tagcase (car as)
                          (atm-var (s d k)
                            (if (and d (atm-value? s all) (not (place-in? s out)))
                                (cons s out)
                                out))
                          (else y out))))))
(define atm-value? (->* (symbol atms) bool)
  (lambda (s as)
    (and (not (null? as))
         (or (tagcase (car as) (atm-var (t d k) (and (not d) (symbol=? s t))) (else y #f))
             (atm-value? s (cdr as))))))
(define place-in? (->* (symbol syms) bool)
  (lambda (s ss) (and (not (null? ss)) (or (symbol=? s (car ss)) (place-in? s (cdr ss))))))
(define why! (->* (string) unit)
  (lambda (s) (if (string=? (get w-why) "") (set w-why s) #u)))
(define ok? (->* () bool) (lambda () (string=? (get w-why) "")))

;; What binds binder `s`: its worlds, in a list of one; none if nothing does yet.
(define bound-of (->* (symbol (listof (tupleof symbol int int) acyclic))
                      (listof (tupleof int int) acyclic))
  (lambda (s bs)
    (cond ((null? bs) nil)
          ((symbol=? s (extract (car bs) 1))
           (list (tuple (extract (car bs) 2) (extract (car bs) 3))))
          (else (bound-of s (cdr bs))))))
(define world-name (->* (int) string) (lambda (w) (string-append "w" (int->string w))))
;; The world after binder `s` from world `at`, among edges `es`, the latest, world `k`, first; -1
;; if none is.
(define edge-to (->* (int symbol (listof (tupleof int symbol) acyclic) int) int)
  (lambda (at s es k)
    (cond ((null? es) -1)
          ((and (= (extract (car es) 1) at) (symbol=? (extract (car es) 2) s)) k)
          (else (edge-to at s (cdr es) (- k 1))))))
;; The world after binder `s` from world `at`, made if new; refused if `s` is bound from another
;; (0, then).
(define step! (->* (int symbol) int)
  (lambda (at s)
    (let ((w (edge-to at s (get w-edges) (- (get w-count) 1))))
      (cond ((>= w 0) w)
            ((not (null? (bound-of s (get w-bound))))
             (begin (if (ok?) (set w-twice #t) #u)
                    (why! (string-append "`" (symbol->string s) "` is bound at two places of "
                                         "the declared environments"))
                    0))
            (else (let ((n (get w-count)))
                    (begin (set w-edges (cons (tuple at s) (get w-edges))) (set w-count (+ n 1))
                           (set w-bound (cons (tuple s at n) (get w-bound)))
                           n)))))))
;; The world after binders `ss` from world `at`, in their ranks' order.
(define steps! (->* (int syms) int)
  (lambda (at ss) (steps-from! at (adjacent-once (ranked ss nil) nil))))
(define steps-from! (->* (int syms) int)
  (lambda (at ss) (if (or (null? ss) (not (ok?))) at (steps-from! (step! at (car ss)) (cdr ss)))))
(define rank-of (->* (symbol (listof (tupleof symbol int) acyclic)) int)
  (lambda (s rs)
    (cond ((null? rs) 2000000000)
          ((symbol=? s (extract (car rs) 1)) (extract (car rs) 2))
          (else (rank-of s (cdr rs))))))
;; Binders `ss` sorted by rank onto `out`, each after those of its rank already there.
(define ranked (->* (syms syms) syms)
  (lambda (ss out) (if (null? ss) out (ranked (cdr ss) (rank-into (car ss) out)))))
(define rank-into (->* (symbol syms) syms)
  (lambda (s ys)
    (cond ((null? ys) (list s))
          ((< (rank-of s (get w-rank)) (rank-of (car ys) (get w-rank))) (cons s ys))
          (else (cons (car ys) (rank-into s (cdr ys)))))))
(define adjacent-once (->* (syms syms) syms)
  (lambda (ss out)
    (cond ((null? ss) (reverse out))
          ((and (not (null? out)) (symbol=? (car ss) (car out))) (adjacent-once (cdr ss) out))
          (else (adjacent-once (cdr ss) (cons (car ss) out))))))
;; Each binder's rank: of `ps`, from the `k`th, those in `exported` first.
(define ranks-of (->* (pvars syms int (listof (tupleof symbol int) acyclic))
                      (listof (tupleof symbol int) acyclic))
  (lambda (ps exported k out)
    (if (null? ps)
        out
        (let ((n (extract (car ps) 1)))
          (ranks-of (cdr ps) exported (+ k 1)
                    (cons (tuple n (if (sym-in? n exported) k (+ 1000000 k))) out))))))
(define sym-in? (->* (symbol syms) bool)
  (lambda (s ss) (and (not (null? ss)) (or (symbol=? s (car ss)) (sym-in? s (cdr ss))))))

;; The world of environment `env` (innermost first, as declared); 0 once a reason not to
;; translate is found.
(define world-of (->* (levels) int)
  (lambda (env) (levels-from! 0 (the levels (reverse env)))))
(define levels-from! (->* (int levels) int)
  (lambda (at ls)
    (if (or (null? ls) (not (ok?)))
        at
        (tagcase (car ls)
          (lv-rib (as)
            (if (any-lit? as)
                (begin (why! "a template's own binder in a declared environment") 0)
                (levels-from! (steps! at (rib-syms! as)) (cdr ls))))
          (lv-cage (s) (levels-from! (steps! at (list s)) (cdr ls)))
          (lv-earlier (as) (begin (why! "what earlier repetitions bound: not yet") 0))
          (lv-shape (n) (begin (why! "a module's names (`with`, `include`): not yet") 0))))))
(define any-lit? (->* (atms) bool)
  (lambda (as)
    (and (not (null? as))
         (or (tagcase (car as) (atm-lit (n d) #t) (else y #f)) (any-lit? (cdr as))))))
(define atm-syms (->* (atms) syms)
  (lambda (as)
    (if (null? as)
        nil
        (tagcase (car as)
          (atm-var (s d k) (cons s (atm-syms (cdr as))))
          (atm-rib-of (s) (cons s (atm-syms (cdr as))))
          (else y (atm-syms (cdr as)))))))

;; The binders of rib `as`: what a use's description's `poly`s bind around a part a constructor's
;; left out, the parameter marked (`binding-of`), the description given there one with no binder a
;; part names; a clause's part named by them, a description of two worlds, not yet
;; (`CLAUDE_CHOICES.md` 294).
(define rib-syms! (->* (atms) syms)
  (lambda (as)
    (if (null? as)
        nil
        (tagcase (car as)
          (atm-rib-of (s)
            (cond ((not (sym-in? s (get w-descs))) (cons s (rib-syms! (cdr as))))
                  ((get w-constructor)
                   (begin (set w-skipped (cons s (get w-skipped))) (rib-syms! (cdr as))))
                  (else (begin (why! (string-append "a part in the scope of what `"
                                                    (symbol->string s) "`'s `poly`s bind, a "
                                                    "use's description: not yet"))
                               nil))))
          (atm-var (s d k) (cons s (rib-syms! (cdr as))))
          (else y (rib-syms! (cdr as)))))))
(define descs-of (->* (pvars) syms)
  (lambda (ps)
    (cond ((null? ps) nil)
          ((= (kind-of (extract (extract (car ps) 2) 1)) 4)
           (cons (extract (car ps) 1) (descs-of (cdr ps))))
          (else (descs-of (cdr ps))))))
;; The places among parameters `ps`, from the `k`th, of those a constructor's part left out.
(define binding-of (->* (pvars int) (listof int acyclic))
  (lambda (ps k)
    (cond ((null? ps) nil)
          ((sym-in? (extract (car ps) 1) (get w-skipped)) (cons k (binding-of (cdr ps) (+ k 1))))
          (else (binding-of (cdr ps) (+ k 1))))))
(define w-binding (ref (listof int acyclic) rs) (new nil))
;; Every world named, the use's first.
(define all-worlds (->* () strings) (lambda () (named-below (- (get w-count) 1) nil)))
;; Worlds `k` and those before it named, onto `out`.
(define named-below (->* (int strings) strings)
  (lambda (k out) (if (< k 0) out (named-below (- k 1) (cons (world-name k) out)))))

(define spaced (->* (strings) string)
  (lambda (ss)
    (cond ((null? ss) "")
          ((null? (cdr ss)) (car ss))
          (else (string-append (car ss) " " (spaced (cdr ss)))))))
(define unmany (->* (sty) sty)
  (lambda (t) (tagcase t (s-many (s) (unmany s)) (else y t))))
;; Signature `t` with its words `()` where a pattern for it is read (`worlds.rs`'s `words_out`):
;; a constructor writes them itself. Not inside its parts, whose families keep them.
(define words-out (->* (sty) sty)
  (lambda (t)
    (tagcase t
      (s-pair (a d) (s-pair (words-out a) (words-out d)))
      (s-import (s b) (s-import (words-out s) b))
      (s-export (s b) (s-export (words-out s) b))
      (s-literal (s) (s-nil))
      (s-mark (s k) (s-nil))
      (else y t))))
;; Whether syntax type `t` exports, at its top or in a choice's (`worlds.rs`'s `exports`).
(define exports? (->* (sty) bool)
  (lambda (t)
    (tagcase t
      (s-export (s b) #t)
      (s-union (ms) (any-exports? ms))
      (s-mu (s r p) (exports? s))
      (s-import (s b) (exports? s))
      (s-many (s) (exports? s))
      (else y #f))))
(define any-exports? (->* (stys) bool)
  (lambda (ms) (and (not (null? ms)) (or (exports? (car ms)) (any-exports? (cdr ms))))))
;; The family of shape `t`, by its key (`macros-graph.fx`): its number, made if new; or why it has
;; no key yet.
(define family-keyed (->* (sty) int)
  (lambda (t)
    (let ((k (graph-key t)))
      (if (string=? (extract k 3) "")
          (family (extract k 1) (extract k 2) (get w-families) 0)
          (begin (why! (extract k 3)) 0)))))
;; The family of shape `t`, its text `x`: its number, made if new.
(define family (->* (string sty families int) int)
  (lambda (x t fs k)
    (cond ((null? fs) (begin (set w-families (append (get w-families) (list (tuple x t)))) k))
          ((string=? x (extract (car fs) 1)) k)
          (else (family x t (cdr fs) (+ k 1))))))
(define shapes-said (->* (families int) string)
  (lambda (fs k)
    (if (null? fs)
        ""
        (string-append " shape" (int->string k) " = " (extract (car fs) 1)
                       (shapes-said (cdr fs) (+ k 1))))))

;; Pattern variable `n`'s type, of `info`, at world `w`; "" once a reason not to translate is
;; found.
(define pvar-type (->* (symbol pinfo int) string)
  (lambda (n info w)
    (let* ((core (unmany (extract info 1))) (depth (extract info 5)) (here (world-name w))
           (shown (string-append "`" (symbol->string n) "`"))
           (t (tagcase core
                (s-bvar () (binder-type n "binder" depth w))
                (s-dvar () (binder-type n (if (place-in? n (get w-places)) "pbinder" "dbinder")
                                        depth w))
                (s-expr () (string-append "(code " here ")"))
                (s-lambda () (string-append "(lambda-code " here ")"))
                (s-id () (string-append "(ident " here ")"))
                (s-type () (string-append "(desc " here ")"))
                (s-label () "label") (s-kind () "kind") (s-data () "datum") (s-nil () "datum")
                (s-leaf (c) (leaf-name c)) (s-literal (s) "unit") (s-mark (s k) "unit")
                (s-defn () (form-type n here))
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
;; A definition's type: from its world to what it exports's, if a level binds it.
(define form-type (->* (symbol string) string)
  (lambda (n here)
    (let ((b (bound-of n (get w-bound))))
      (if (null? b)
          (string-append "(form " here " " here ")")
          (string-append "(form " (world-name (extract (car b) 1)) " "
                         (world-name (extract (car b) 2)) ")")))))
;; A binder's type, of sort `sort`: one binder, or a list of them by ellipsis, one chain; bound
;; nowhere a part is, a world of its own after `w`.
(define binder-type (->* (symbol string int int) string)
  (lambda (n sort depth w)
    (let ((b (bound-of n (get w-bound))))
      (if (null? b)
          (let ((after (step! w n)))
            (begin (set w-loose (append (get w-loose) (list (symbol->string n))))
                   (string-append "(" sort " " (world-name w) " " (world-name after) ")")))
          (string-append "(" sort (if (= depth 0) " " "s ") (world-name (extract (car b) 1)) " "
                         (world-name (extract (car b) 2)) ")")))))
;; A part of a compound shape: a family of its own, by its shape, at its world; and, if it exports,
;; the worlds its binders take the one it is bound from to.
(define part-type (->* (symbol sty string) string)
  (lambda (n core here)
    (let ((k (int->string (family-keyed core)))
          (b (bound-of n (get w-bound))))
      (if (null? b)
          (string-append "(shape" k " " here ")")
          (string-append "(shape" k " " here " " (world-name (extract (car b) 1)) " "
                         (world-name (extract (car b) 2)) ")")))))

;; Pattern variables `ps`, each at its world of `ws`: their parameters, each its name and type. A
;; variable under an ellipsis is a part of its group's elements, not a parameter.
(define-type said-params (listof (tupleof string string) acyclic))
(define params-of (->* (pvars (listof int acyclic)) said-params)
  (lambda (ps ws)
    (if (or (null? ps) (not (ok?)))
        nil
        (let* ((n (extract (car ps) 1)) (info (extract (car ps) 2))
               (t (cond ((> (extract info 5) 0) "")
                        ((null? (extract info 4)) (pvar-type n info (car ws)))
                        (else (begin (why! (string-append "`" (symbol->string n) "` is a typed "
                                                          "hole: not yet"))
                                     "")))))
          (cond ((not (ok?)) nil)
                ((> (extract info 5) 0) (params-of (cdr ps) (cdr ws)))
                (else (cons (tuple (symbol->string n) t) (params-of (cdr ps) (cdr ws)))))))))
;; Each variable's world; one under an ellipsis its group's family's, not the clause's.
(define worlds-of (->* (pvars) (listof int acyclic))
  (lambda (ps)
    (if (null? ps)
        nil
        (let ((w (if (> (extract (extract (car ps) 2) 5) 0)
                     0
                     (world-of (extract (extract (car ps) 2) 2)))))
          (cons w (worlds-of (cdr ps)))))))

;; A list by ellipsis in a clause's pattern under no other (step 2b, the user's "Okay",
;; 2026-12-18; `worlds.rs`'s `Group`): one value of the signature's family there, a parameter of
;; its own, `%gN`, whose elements' parts are the variables under it. Its type, the environment it
;; is in, those variables, and its element's pattern.
(define-type group (tupleof sty levels syms syn))
(define-type groups (listof group acyclic))
;; Groups `gs`, from the `i`th: their parameters, each its family at the world it is in; and, if it
;; exports, the worlds its binders take that one to, one after another (or, none in scope of a
;; part, a world of its own after it).
(define groups-params (->* (groups int) said-params)
  (lambda (gs i)
    (if (or (null? gs) (not (ok?)))
        nil
        (let* ((name (string-append "%g" (int->string i))) (t (group-type (car gs) name)))
          (if (ok?) (cons (tuple name t) (groups-params (cdr gs) (+ i 1))) nil)))))
(define group-type (->* (group string) string)
  (lambda (g name)
    (let* ((here (world-of (extract g 2))) (core (extract g 1))
           (k (int->string (family-keyed core))))
      (if (exports? core)
          (let ((es (edges-sorted (edges-of (extract g 3)) nil)))
            (cond
              ((and (null? es) (null? (extract g 3)))
               (begin (why! (string-append "`" name "` exports, and has no parts: not yet")) ""))
              ((null? es)
               (begin
                 (set w-loose (append (get w-loose) (list name)))
                 (let ((after (step! here (car (extract g 3)))))
                   (string-append "(shape" k " " (world-name here) " " (world-name here) " "
                                  (world-name after) ")"))))
              (else
                (let* ((from (extract (car es) 1)) (to (chain-end from es (len-edges es))))
                  (if (< to 0)
                      (begin (why! (string-append "`" name "`'s binders are not one after another"))
                             "")
                      (string-append "(shape" k " " (world-name here) " " (world-name from) " "
                                     (world-name to) ")"))))))
          (string-append "(shape" k " " (world-name here) ")")))))
(define-type edges (listof (tupleof int int) acyclic))
(define edges-of (->* (syms) edges)
  (lambda (vs)
    (if (null? vs) nil (append (bound-of (car vs) (get w-bound)) (edges-of (cdr vs))))))
;; Edges `es` sorted onto `out`, each once.
(define edges-sorted (->* (edges edges) edges)
  (lambda (es out) (if (null? es) out (edges-sorted (cdr es) (edge-into (car es) out)))))
(define edge-into (->* ((tupleof int int) edges) edges)
  (lambda (e out)
    (cond ((null? out) (list e))
          ((and (= (extract e 1) (extract (car out) 1)) (= (extract e 2) (extract (car out) 2)))
           out)
          ((or (< (extract e 1) (extract (car out) 1))
               (and (= (extract e 1) (extract (car out) 1))
                    (< (extract e 2) (extract (car out) 2))))
           (cons e out))
          (else (cons (car out) (edge-into e (cdr out)))))))
(define len-edges (->* (edges) int)
  (lambda (es) (len-edges-onto es 0)))
(define len-edges-onto (->* (edges int) int)
  (lambda (es n) (if (null? es) n (len-edges-onto (cdr es) (+ n 1)))))
;; From world `at`, `k` edges of `es` on, each from where the last went; -1 where none is.
(define chain-end (->* (int edges int) int)
  (lambda (at es k)
    (if (= k 0)
        at
        (let ((e (edge-from at es)))
          (if (< e 0) -1 (chain-end e es (- k 1)))))))
(define edge-from (->* (int edges) int)
  (lambda (at es)
    (cond ((null? es) -1)
          ((= (extract (car es) 1) at) (extract (car es) 2))
          (else (edge-from at (cdr es))))))
;; Groups `gs` as reported, from the `i`th: ` %gN = pattern ...`.
(define groups-said (->* (groups int) string)
  (lambda (gs i)
    (if (null? gs)
        ""
        (string-append " %g" (int->string i) " = " (show-syn (extract (car gs) 4)) " ..."
                       (groups-said (cdr gs) (+ i 1))))))
;; What a use of a macro of definitions (`defn` 1) defines, `declared` (`pattern-vars`'s, a list
;; of one if its signature says), its binders; or, where the pattern is one part, `root`, whose
;; shape exports (a `begin`'s definitions), that part.
(define exported-of (->* (pvars int (listof (tupleof atms syms) acyclic) syms) syms)
  (lambda (ps defn declared root)
    (cond ((not (or (= defn 1) (= defn 4))) nil)
          ((not (null? declared))
           (append (atm-syms (extract (car declared) 1)) (extract (car declared) 2)))
          ((and (not (null? root)) (root-exports? (car root) ps)) root)
          (else nil))))
(define root-exports? (->* (symbol pvars) bool)
  (lambda (r ps)
    (and (not (null? ps))
         (if (symbol=? r (extract (car ps) 1))
             (let ((info (extract (car ps) 2)))
               (and (= (extract info 5) 0) (exports? (extract info 1))))
             (root-exports? r (cdr ps))))))
;; A clause's pattern variables `ps`, in the order its pattern has them, as `clause_worlds` says
;; them, and what a use makes (`defn`: 0 an expression, 1 definitions, 2 a description; a family's
;; member, 3, or 4 if the family exports), and what it defines (`exported-of`): its type over the
;; clause's worlds, or `not translated: ` and why, the first reason found.
(define-type declareds (listof (tupleof atms syms) acyclic))
(define clause-worlds (->* (pvars groups int declareds syms) string)
  (lambda (ps gs defn declared root) (worlds-with ps gs defn declared root nil #f #f)))
;; A constructor's (a kernel form's, a definition's, a macro's): what a use's description's
;; `poly`s bind around a part left out, the parameter marked (`w-binding`).
(define constructor-worlds (->* (pvars groups int declareds syms) string)
  (lambda (ps gs defn declared root) (worlds-with ps gs defn declared root nil #f #t)))
;; A family's member (`member_worlds`), family `f` its own type, `shape0`: what it exports chained
;; from a world of its own, or, where its parts are in the scope of what it exports, from theirs.
;; The families its parts are of are then `w-families`, itself first.
(define member-worlds (->* (pvars groups sty declareds syms) string)
  (lambda (ps gs f declared root)
    (let* ((defn (if (exports? f) 4 3)) (k (graph-key f))
           (fs (the families (list (tuple (extract k 1) (extract k 2)))))
           (t (worlds-with ps gs defn declared root fs #t #t)))
      (if (get w-twice) (worlds-with ps gs defn declared root fs #f #t) t))))
;; `clause-worlds`, the families numbered from `fs` on, and, if `separate`, what is exported
;; chained from a world of its own.
;; The last translated, as `worlds.rs`'s `Said` has it: its parameters and its result's type;
;; whether it is a clause of a macro whose signature says `defn` and not what a use defines
;; (`open`); and its binders bound nowhere a part is (`loose`), whose worlds the signature does not
;; say.
(define w-params (ref said-params rs) (new nil))
(define w-result (ref string rs) (new ""))
(define w-open (ref bool rs) (new #f))
(define w-loose (ref strings rs) (new nil))
(define params-said (->* (said-params) strings)
  (lambda (ps)
    (if (null? ps)
        nil
        (cons (string-append "(" (extract (car ps) 1) " " (extract (car ps) 2) ")")
              (params-said (cdr ps))))))
(define worlds-with (->* (pvars groups int declareds syms families bool bool) string)
  (lambda (ps gs defn declared root fs separate constructor)
    (let ((exported (exported-of ps defn declared root)))
      (begin
        (set w-edges nil) (set w-count 1) (set w-bound nil) (set w-twice #f) (set w-loose nil)
        (set w-affine (affines-of ps))
        (set w-rank (ranks-of ps exported 0 nil)) (set w-families fs) (set w-why "")
        (set w-descs (descs-of ps)) (set w-constructor constructor) (set w-skipped nil)
        ;; A clause of a description that says what its `poly`s bind, which a definition's value
        ;; sees: a description of two worlds, not yet (`CLAUDE_CHOICES.md` 294).
        (if (and (not constructor) (= defn 2) (not (null? declared))
                 (not (and (null? (extract (car declared) 1)) (null? (extract (car declared) 2)))))
            (why! "a description that says what its `poly`s bind, `(desc d …)`: not yet")
            #u)
        (let* ((start (if (and separate (= defn 4))
                          (begin (set w-edges (list (tuple -1 '%start))) (set w-count 2) 1)
                          0))
               (after (steps! start exported))
               (u (set w-places (places-of ps gs declared)))
               (ws (if (ok?) (worlds-of ps) nil))
               (params (if (ok?) (params-of ps ws) nil))
               (params (if (ok?) (append params (groups-params gs 0)) nil))
               (result (cond ((= defn 1) (string-append "(form w0 " (world-name after) ")"))
                             ((= defn 2) "(desc w0)")
                             ((= defn 3) "(shape0 w0)")
                             ((= defn 4) (string-append "(shape0 w0 " (world-name start) " "
                                                        (world-name after) ")"))
                             (else "(code w0)"))))
          (if (ok?)
              (begin
                (set w-params params) (set w-result result) (set w-binding (binding-of ps 0))
                (set w-open (and (= defn 1) (= after 0)))
                (string-append "(poly (" (spaced (worlds-said (all-worlds))) ") (subr pure ("
                               (spaced (params-said params)) ") " result "))"
                               (shapes-said (get w-families) 0) (groups-said gs 0)))
              (string-append "not translated: " (get w-why))))))))
(define worlds-said (->* (strings) strings)
  (lambda (ws)
    (if (null? ws) nil (cons (string-append "(" (car ws) " world)") (worlds-said (cdr ws))))))
;; Clause of macro `name` reported, if `FIXPT_MACRO_WORLDS=1` (or `FIXPT_MACRO_SHADOW=1`, the
;; default, which keeps only its elaboration, for shadow mode), its pattern variables, what it
;; defines and its groups, `pv`, and its pattern if it is one part, `root`; and, if translated,
;; kept with its template for the elaborator (`macros-elaborate.fx`), which says it once the macro
;; is defined, and with its signature and pattern, which a `define-syntax` in it reads (step 2f).
(define-type pending
  (tupleof symbol syn strings said-params string families bool strings groups sty syn
           (listof (tupleof string int) acyclic)))
(define w-pending (ref (listof pending acyclic) rs) (new nil))
;; A definition of macros refused, or a program begun (`macros-at!`): no clause waits, of a
;; definition refused, or of a macro that no top-level definition made (in a `module`, by an
;; expansion), whose templates' checks the parser does not run.
(define worlds-begin! (->* () unit) (lambda () (begin (set w-pending nil) (set w-refused nil))))
;; The clauses of a definition Herman's checker refused, waiting for shadow mode
;; (`macros-elaborate.fx`'s `refused-said`, which `syn.rs`'s `check_with_fx26_checker` asks for
;; once the checker is done): those kept since `n` clauses waited (`pending-count`); none waits.
(define w-refused (ref (listof pending acyclic) rs) (new nil))
(define pending-count (->* () int) (lambda () (pendings-length (get w-pending))))
(define worlds-refused! (->* (int) unit)
  (lambda (n)
    (begin (set w-refused (append (get w-refused) (pendings-dropped n (get w-pending))))
           (set w-pending nil))))
(define pendings-length (->* ((listof pending acyclic)) int)
  (lambda (ps) (if (null? ps) 0 (+ 1 (pendings-length (cdr ps))))))
(define pendings-dropped (->* (int (listof pending acyclic)) (listof pending acyclic))
  (lambda (n ps) (if (or (<= n 0) (null? ps)) ps (pendings-dropped (- n 1) (cdr ps)))))
(define worlds-report! (->* (symbol (tupleof pvars declareds groups) int syms syn sty syn) unit)
  (lambda (name pv defn root template sig pattern)
    (if (or (string=? (%macros:limit "WORLDS") "=1") (string=? (%macros:limit "SHADOW") "=1"))
        (let* ((ps (extract pv 1)) (gs (extract pv 3))
               (t (clause-worlds ps gs defn (extract pv 2) root)))
          (begin
            (%macros:worlds (string-append "worlds: `" (symbol->string name) "`: " t))
            (if (ok?)
                (set w-pending
                     (append (get w-pending)
                             (list (tuple name template (all-worlds) (get w-params) (get w-result)
                                          (get w-families) (get w-open) (get w-loose) gs sig
                                          pattern (get w-affine)))))
                #u)))
        #u)))
;; The binders of the `poly`s at the top of the description at node `at`,
;; outermost first (`Checker::bind_signature`'s); a use's description there,
;; what its `poly`s bind (`CLAUDE_CHOICES.md` 294). A macro's use there gives
;; what its signature says, found where this is evaluated (`poly-forms`).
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
        (k-pvar (n) (if (and (pvar? n ps) (= (kind-of (extract (car (pvar-of n ps)) 1)) 4))
                        (list (atm-rib-of n))
                        nil))
        (else y (the atms nil))))))
(define entry-binders (->* ((listof int acyclic)) atms)
  (lambda (es)
    (if (null? es)
        nil
        (let ((rest (entry-binders (cdr es))))
          (tagcase (node-kids (car es))
            (k-desc (parts)
              (tagcase (node-kids (car parts))
                ;; Under `...`, every repetition's, as a rib of `(d ...)` says it.
                (k-pvar (n) (cons (atm-var n #t (if (repeated? (car es)) 1 0)) rest))
                (k-binder (n d) (cons (atm-lit (car parts) #t) rest))
                (else y rest)))
            (else y rest))))))
;; Levels `ls` as a refusal says them (`macros-scopes.fx`'s `scope-said`).
(define levels-said (->* (levels pvars) (listof string acyclic))
  (lambda (ls ps)
    (if (null? ls)
        nil
        (let ((rest (levels-said (cdr ls) ps)))
          (tagcase (car ls)
            (lv-rib (as) (cons (atms-said as ps) rest))
            (lv-earlier (as)
              (cons (string-append "the earlier repetitions' " (atms-said as ps)) rest))
            (lv-cage (n) (cons (string-append "what `" (symbol->string n) "` gives") rest))
            (lv-shape (m) rest))))))
(define atms-said (->* (atms pvars) string)
  (lambda (as ps) (and-joined (sorted-strings (atm-names as ps) nil))))
(define atm-names (->* (atms pvars) (listof string acyclic))
  (lambda (as ps)
    (if (null? as)
        nil
        (let ((rest (atm-names (cdr as) ps)))
          (tagcase (car as)
            ;; Gathered by `k` lists, `((x ...) ...)`; a description's binder
            ;; said so.
            (atm-var (n d k)
              (let ((s (string-append "`" (with-lists (symbol->string n) k) "`")))
                (cons (if d (string-append s ", a description") s) rest)))
            (atm-rib-of (n)
              (cons (if (desc-pvar? n ps)
                        (string-append "what `" (symbol->string n) "`'s `poly`s bind")
                        (string-append "`(" (symbol->string n) " ...)`"))
                    rest))
            (atm-lit (t d) rest))))))
;; Whether pattern variable `n` is a description's part.
(define desc-pvar? (->* (symbol pvars) bool)
  (lambda (n ps) (and (pvar? n ps) (= (kind-of (extract (car (pvar-of n ps)) 1)) 4))))
(define with-lists (->* (string int) string)
  (lambda (s k) (if (<= k 0) s (with-lists (string-append "(" s " ...)") (- k 1)))))
(define and-joined (->* ((listof string acyclic)) string)
  (lambda (ss)
    (cond ((null? ss) "")
          ((null? (cdr ss)) (car ss))
          (else (string-append (car ss) " and " (and-joined (cdr ss)))))))
