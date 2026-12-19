;;; One checker for macros, step 2a (`docs/research/macros-one-checker.md`): a clause's pattern
;;; variables' types as FX-26 types over worlds, under the user's decision A (2026-12-17), as the
;;; Rust expander's `macros/worlds.rs` has them, which says why; the same text, character for
;;; character (`tests/macros_both.rs`). Each distinct environment the signature declares around a
;;; pattern variable has a world, `w0` the use's, reached one binder at a time (a level is a
;;; telescope, 2026-12-18); each binder of the use bound on one edge between two, its type
;;; `(binder from to)`; what a definition exports first, its result the world after it. Read-only:
;;; reported where `FIXPT_MACRO_WORLDS=1`, never refusing a macro. Part of the expander: loaded by
;;; `macros-align.fx`, loading `macros-nodes.fx`, which this file gives on.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define nodes-module ((proj (load-module "fx26:macros-nodes.fx") rs re rm rc rp)))
(define types-module (with nodes-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types (type syn))
(import types-module leaf-name s-expr s-bvar s-id s-data s-type s-label s-nil s-leaf s-literal
        s-pair s-import s-export s-mark s-mu s-var s-many s-union s-typed s-lambda s-defn s-dvar
        s-kind s-item s-rules atm-var atm-rib-of atm-lit (type sty stys atm atms))
(import nodes-module lv-rib lv-cage lv-earlier lv-shape (type level levels pinfo pvars strings))
(import types-module show-syn)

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
;; Whether the reason is a binder bound at two places (`member-worlds` tries again).
(define w-twice (ref bool rs) (new #f))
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
                (levels-from! (steps! at (atm-syms as)) (cdr ls))))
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

;; Every world named, the use's first.
(define all-worlds (->* () strings) (lambda () (named-below (- (get w-count) 1) nil)))
;; Worlds `k` and those before it named, onto `out`.
(define named-below (->* (int strings) strings)
  (lambda (k out) (if (< k 0) out (named-below (- k 1) (cons (world-name k) out)))))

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
;; Signature `t` with its words `()` where a pattern for it is read (`worlds.rs`'s `words_out`):
;; a constructor writes them itself. Not inside its parts, whose families keep them.
(define words-out (->* (sty) sty)
  (lambda (t)
    (tagcase t
      (s-pair (a d) (s-pair (words-out a) (words-out d)))
      (s-import (s b) (s-import (words-out s) b))
      (s-export (s b) (s-export (words-out s) b))
      (s-literal (s) (s-nil))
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
                (s-dvar () (binder-type n "dbinder" depth w))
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
    (let ((k (int->string (family (sty-text core) core (get w-families) 0)))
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
           (k (int->string (family (sty-text core) core (get w-families) 0))))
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
  (lambda (ps gs defn declared root) (worlds-with ps gs defn declared root nil #f)))
;; A family's member (`member_worlds`), family `f` its own type, `shape0`: what it exports chained
;; from a world of its own, or, where its parts are in the scope of what it exports, from theirs.
;; The families its parts are of are then `w-families`, itself first.
(define member-worlds (->* (pvars groups sty declareds syms) string)
  (lambda (ps gs f declared root)
    (let* ((defn (if (exports? f) 4 3)) (fs (the families (list (tuple (sty-text f) f))))
           (t (worlds-with ps gs defn declared root fs #t)))
      (if (get w-twice) (worlds-with ps gs defn declared root fs #f) t))))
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
(define worlds-with (->* (pvars groups int declareds syms families bool) string)
  (lambda (ps gs defn declared root fs separate)
    (let ((exported (exported-of ps defn declared root)))
      (begin
        (set w-edges nil) (set w-count 1) (set w-bound nil) (set w-twice #f) (set w-loose nil)
        (set w-rank (ranks-of ps exported 0 nil)) (set w-families fs) (set w-why "")
        (let* ((start (if (and separate (= defn 4))
                          (begin (set w-edges (list (tuple -1 '%start))) (set w-count 2) 1)
                          0))
               (after (steps! start exported)) (ws (if (ok?) (worlds-of ps) nil))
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
                (set w-params params) (set w-result result)
                (set w-open (and (= defn 1) (= after 0)))
                (string-append "(poly (" (spaced (worlds-said (all-worlds))) ") (subr pure ("
                               (spaced (params-said params)) ") " result "))"
                               (shapes-said (get w-families) 0) (groups-said gs 0)))
              (string-append "not translated: " (get w-why))))))))
(define worlds-said (->* (strings) strings)
  (lambda (ws)
    (if (null? ws) nil (cons (string-append "(" (car ws) " world)") (worlds-said (cdr ws))))))
;; Clause of macro `name` reported, if `FIXPT_MACRO_WORLDS=1`, its pattern variables `ps`, what it
;; defines, `declared`, and its pattern if it is one part, `root`; and, if translated, kept with
;; its template for the elaborator (`macros-elaborate.fx`), which says it once the macro is
;; defined.
(define-type pending
  (tupleof symbol syn strings said-params string families bool strings groups))
(define w-pending (ref (listof pending acyclic) rs) (new nil))
;; A definition of macros refused, or a program begun (`macros-at!`): no clause waits, of a
;; definition refused, or of a macro that no top-level definition made (in a `module`, by an
;; expansion), whose templates' checks the parser does not run.
(define worlds-begin! (->* () unit) (lambda () (set w-pending nil)))
(define worlds-report! (->* (symbol pvars groups int declareds syms syn) unit)
  (lambda (name ps gs defn declared root template)
    (if (string=? (%macros:limit "WORLDS") "=1")
        (let ((t (clause-worlds ps gs defn declared root)))
          (begin
            (%macros:worlds (string-append "worlds: `" (symbol->string name) "`: " t))
            (if (ok?)
                (set w-pending
                     (append (get w-pending)
                             (list (tuple name template (all-worlds) (get w-params) (get w-result)
                                          (get w-families) (get w-open) (get w-loose) gs))))
                #u)))
        #u)))
