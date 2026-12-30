;;; One checker for macros, step 2f (`docs/research/macros-one-checker.md`): the macros a template
;;; defines, as `macros.rs`'s `inner_macros` and `inner_read` read them. Each `define-syntax` in a
;;; clause's template, at any depth, its clauses aligned with the defined macro's signature, kept
;;; by the form's place for the elaborator (`macros-elaborate.fx`), which loads this file and gives
;;; on what it loads.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define terms-module ((proj (load-module "fx26:macros-elaborate-terms.fx") rs re rm rc rp)))
(define templates-module (with terms-module templates-module))
(define macros-module (with templates-module macros-module))
(define files-module (with macros-module files-module))
(define align-module (with files-module align-module))
(define worlds-module (with align-module worlds-module))
(define nodes-module (with worlds-module nodes-module))
(define words-module (with nodes-module words-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted (type syn))
(import parser-module syn-start syn-end syn-symbol? syn-symbol syn-name len nth parse-tag p-ok
        p-err (type syns-a names presult) (effect parses))
(import types-module split s-export s-nil bind-rib s-pair s-import s-literal s-mark s-many
        s-label syn-keyword? show-syn (type sty entries))
(import macros-module pattern-vars)
(define defines-module (with macros-module defines-module))
(import defines-module transformer? rules? head-word inner-fail written-read signature-read rib-sig
        map-unescaped inner-inferred (type written-got signed-got))
(import nodes-module earlier-saved earlier-begin! earlier-restore! syntax-sig-read)
(import worlds-module clause-worlds ok? all-worlds w-params w-result w-families w-open w-loose
        w-why w-affine (type families pending said-params groups))
(import terms-module t-var user user-var t-app t-fresh str-in? world-found var? unify! fresh!
        ty-of sort-ty? type-worlds lib-ty el-loops-at el-looped (type ty term terms strs loop-at))
(import templates-module mac-word? mref-word? kernel-entries lib-type words-of inner (type entry))
(define own-module (with terms-module own-module))
(import own-module macro-binders)
(import align-module invariant-said?)

;; Each `define-syntax` found, by its form's place: why its macro is not elaborated ("" if it is),
;; and its clauses, each kept as a clause of a macro is (`pending`), with its signature and
;; pattern.
(define-type inner-clauses (listof pending acyclic))
(define-type inner-entry (tupleof int int string inner-clauses))
(define inner-found (ref (listof inner-entry acyclic) rs) (new nil))
;; The `define-syntax`es in clause `p`'s template, each read (`inner-found`); and the families of
;; the clause and of them all, the clause's first, as `macros.rs` closes them.
(define inner-collect! (->* (pending) families)
  (lambda (p)
    (begin
      (set inner-found nil)
      (inner-walk! (extract p 2) (extract p 11) (extract p 10) (extract p 1))
      (append (extract p 6) (found-families (get inner-found))))))
(define found-families (->* ((listof inner-entry acyclic)) families)
  (lambda (es)
    (if (null? es) nil (append (clauses-families (extract (car es) 4)) (found-families (cdr es))))))
(define clauses-families (->* (inner-clauses) families)
  (lambda (cs)
    (if (null? cs) nil (append (extract (car cs) 6) (clauses-families (cdr cs))))))
;; The `define-syntax` at `s`'s place: why not, and its clauses, in a list of one; none if none is.
(define inner-at (->* (syn) (listof inner-entry acyclic))
  (lambda (s) (inner-at-in (syn-start s) (syn-end s) (get inner-found))))
(define inner-at-in (->* (int int (listof inner-entry acyclic)) (listof inner-entry acyclic))
  (lambda (a b es)
    (cond ((null? es) nil)
          ((and (= a (extract (car es) 1)) (= b (extract (car es) 2))) (list (car es)))
          (else (inner-at-in a b (cdr es))))))
;; Each `define-syntax` in template `t`, of a clause of pattern `pattern` and signature `sig`, of
;; macro `name`: read, then the templates of its clauses.
(define inner-walk! (->* (syn syn sty symbol) unit)
  (lambda (t pattern sig name)
    (let ((items (tagcase t (lst (items d a b x) items) (else y nil))))
      (if (and (>= (len items) 3) (syn-symbol? (car items))
               (string=? (syn-name (car items)) "define-syntax"))
          (let ((r (inner-read items pattern sig name)))
            (begin
              (set inner-found (append (get inner-found)
                                       (list (tuple (syn-start t) (syn-end t) (extract r 1)
                                                    (extract r 2)))))
              (inner-walk-clauses! (extract r 2) name)))
          (inner-walk-each! items pattern sig name)))))
(define inner-walk-each! (->* (syns-a syn sty symbol) unit)
  (lambda (xs pattern sig name)
    (if (null? xs)
        #u
        (begin (inner-walk! (car xs) pattern sig name)
               (inner-walk-each! (cdr xs) pattern sig name)))))
(define inner-walk-clauses! (->* (inner-clauses symbol) unit)
  (lambda (cs name)
    (if (null? cs)
        #u
        (begin (inner-walk! (extract (car cs) 2) (extract (car cs) 11) (extract (car cs) 10) name)
               (inner-walk-clauses! (cdr cs) name)))))
(define inner-none (->* (string) (tupleof string inner-clauses))
  (lambda (why) (tuple why (the inner-clauses nil))))
;; `(define-syntax n [σ] transformer)`, `items`: why its macro is not elaborated, or its clauses.
;; Its signature, the one the clause's signature says a use defines by that name, else the one it
;; writes.
(define inner-read (->* (syns-a syn sty symbol) (tupleof string inner-clauses))
  (lambda (items pattern sig name)
    (let ((t (nth items (- (len items) 1))) (rest (cdr (cdr items))))
      (cond
        ((transformer? t) (inner-none "a procedural macro a template defines: not yet"))
        ;; An alias, a trailmark or a syntax type.
        ((and (= (len rest) 1) (or (syn-symbol? t) (string=? (head-word t) "trailmark")
                                   (string=? (head-word t) "syntax-type")))
         (inner-none "a macro a template defines, not by `syntax-rules`: not yet"))
        (else
          (let ((w (written-read items)))
            (if (not (string=? (extract w 1) ""))
                (inner-none (string-append "a macro a template defines: " (extract w 1)))
                (inner-signed w items pattern sig name))))))))
(define inner-signed (->* (written-got syns-a syn sty symbol) (tupleof string inner-clauses))
  (lambda (w items pattern sig name)
    (let* ((said (rib-sig sig pattern (syn-symbol (nth items 1))))
           (got (cond ((not (null? said))
                       (tuple "" (extract (car said) 1) (extract (car said) 2)))
                      ((null? (extract w 2)) (inner-inferred w items pattern))
                      (else (signature-read (car (extract w 2)))))))
      (if (not (string=? (extract got 1) ""))
          (inner-none (extract got 1))
          (let ((saved (earlier-saved)))
            (begin
              (earlier-begin! (extract got 2))
              (let ((r (inner-clauses-read (map-unescaped (extract w 4)) (extract got 2)
                                           (extract got 3) (extract w 3) name nil)))
                (begin (earlier-restore! saved) r))))))))
;; Clauses `cs`, each aligned with signature `sig`, of what it makes `made` and literals `lits`:
;; why not, or each kept, onto `out`.
(define inner-clauses-read
  (->* (syns-a sty int names symbol inner-clauses) (tupleof string inner-clauses))
  (lambda (cs sig made lits name out)
    (if (null? cs)
        (tuple "" (reverse out))
        (let* ((parts (tagcase (car cs) (lst (items d a b x) items) (else y nil)))
               (whole (if (null? parts) nil (split (car parts)))))
          (if (or (not (= (len parts) 2)) (null? whole))
              (inner-none (string-append "a clause of a macro a template defines, not "
                                         "`((_ . pattern) template)`"))
              (let ((r (clause-read (car (cdr whole)) (nth parts 1) sig made lits name)))
                (if (not (string=? (extract r 1) ""))
                    (inner-none (extract r 1))
                    (inner-clauses-read (cdr cs) sig made lits name
                                        (append (extract r 2) out)))))))))
;; Pattern `p` and template `t` of a clause, aligned with `sig`: why not, or kept, in a list of one.
(define inner-kept (ref inner-clauses rs) (new nil))
(define clause-read (->* (syn syn sty int names symbol) (tupleof string inner-clauses))
  (lambda (p t sig made lits name)
    (tagcase (prompt parse-tag
                     (let* ((pv (pattern-vars inner-fail sig p made lits))
                            (root (if (syn-symbol? p) (list (syn-symbol p)) nil))
                            (said (clause-worlds (extract pv 1) (extract pv 3) made (extract pv 2)
                                                 root)))
                       (begin
                         (set inner-kept
                              (if (ok?)
                                  (list (tuple name t (all-worlds) (get w-params) (get w-result)
                                               (get w-families) (get w-open) (get w-loose)
                                               (extract pv 3) sig p (get w-affine)))
                                  nil))
                         (p-ok nil)))
                     (lambda ((r presult)) r))
      (p-err (why a b) (inner-none (string-append "a clause of a macro a template defines: " why)))
      (else y (if (null? (get inner-kept))
                  (inner-none (string-append "a clause of a macro a template defines, not "
                                             "translated: " (get w-why)))
                  (tuple "" (get inner-kept)))))))
;; The clause's parameters, each its name and type; the macro's name; and why it is not
;; elaborated, the first reason found ("" if none is).
(define el-params (ref (listof (tupleof string ty) acyclic) rs) (new nil))
(define el-name (ref symbol rs) (new 'none))
(define el-why (ref string rs) (new ""))
;; The template's own binders' names, by the first pass (`el-finding`); those bound so far
;; (`own`); the clause's result's type, which `m-fresh` makes; and why it is not elaborated, found
;; where no error is said at once.
(define el-own-names (ref strs rs) (new nil))
;; Those that bind descriptions (a description's, a place's), by the first pass (step 3).
(define el-own-dnames (ref strs rs) (new nil))
;; A template's own binder, bound: its name; the parameter it is in the clause's definition, its
;; name but where a binder of that name is around it (`name/fK`); the world it is from and its
;; own; the sort of the macro it binds, `macI`, if it binds one, else ""; and its sort, `binder`, a
;; value's, `dbinder`, a description's, or `pbinder`, a place's (`elaborate.rs`'s `Own`).
(define-type own (tupleof string string string string string string))
(define-type owns (listof own acyclic))
(define el-own (ref owns rs) (new nil))
;; Each use's binder placed past the template's own binders (step 2g): its name, the world it is
;; placed at and its term there; and each use's binder written as a member of a family that binds
;; (a rib), its name and the world the rib's scope is.
(define el-lifted (ref (listof (tupleof string string term) acyclic) rs) (new nil))
(define el-rib-of (ref (listof (tupleof string string) acyclic) rs) (new nil))
(define el-finding (ref bool rs) (new #f))
(define el-not-yet (ref string rs) (new ""))
(define el-ok? (->* () bool) (lambda () (string=? (get el-why) "")))
;; The groups in scope, innermost last, each its parameter's name, its type, its elements' pattern
;; and the pattern variables they have; how many loops are made; the effect of a clause with any;
;; and how many loops are around what is elaborated.
(define-type scope (tupleof string ty syn strs))
(define-type scopes (listof scope acyclic))
(define el-groups (ref scopes rs) (new nil))
(define el-loops (ref int rs) (new 0))
(define el-depth (ref int rs) (new 0))
;; Whether the description written is a `sumof`'s or `productof`'s item, `(label type)`; and the
;; label part placed there, its first.
;; The clause's name; the names from outside it, where it is a clause of a macro a template defines
;; (step 2f), each code of a world `oK` of its own; how many `define-syntax`es it has elaborated;
;; and the witnesses waiting, each its name, its clause, and its names from outside.
(define el-clause (ref string rs) (new "m-clause"))
(define el-outside (ref strs rs) (new nil))
(define el-defined (ref int rs) (new 0))
(define-type witness (tupleof string pending strs))
(define el-todo (ref (listof witness acyclic) rs) (new nil))
(define el-in-sum (ref bool rs) (new #f))
(define el-label (ref strs rs) (new nil))
(define no! (->* (string) term)
  (lambda (why) (begin (if (el-ok?) (set el-why why) #u) (t-var ""))))
(define param-of (->* (string (listof (tupleof string ty) acyclic)) (listof ty acyclic))
  (lambda (n ps)
    (cond ((null? ps) nil)
          ((string=? n (extract (car ps) 1)) (list (extract (car ps) 2)))
          (else (param-of n (cdr ps))))))
(define head-name (->* (syn) strs)
  (lambda (s)
    (let ((p (split s)))
      (if (and (not (null? p)) (syn-symbol? (car p)))
          (list (§symbol->string (syn-symbol (car p))))
          nil))))
(define listish? (->* (syn) bool)
  (lambda (s)
    (tagcase s (lst (items d a b x) (not (null? items))) (dotted (i t d a b x) #t) (else y #f))))
(define has-dots? (->* (syn) bool)
  (lambda (s) (str-in? "..." (names-in s nil))))
;; The names in syntax `s`, in order, onto `out`'s end.
(define names-in (->* (syn strs) strs)
  (lambda (s out)
    (if (syn-symbol? s)
        (append out (list (§symbol->string (syn-symbol s))))
        (let ((p (split s))) (if (null? p) out (names-in (car (cdr p)) (names-in (car p) out)))))))
(define group-var? (->* (string scopes) bool)
  (lambda (n gs)
    (and (not (null? gs)) (or (str-in? n (extract (car gs) 4)) (group-var? n (cdr gs))))))
(define mentions-param? (->* (syn) bool)
  (lambda (s)
    (if (syn-symbol? s)
        (let ((n (§symbol->string (syn-symbol s))))
          (or (not (null? (param-of n (get el-params)))) (group-var? n (get el-groups))))
        (let ((p (split s)))
          (and (not (null? p)) (or (mentions-param? (car p)) (mentions-param? (car (cdr p)))))))))
(define str-index (->* (string strs int) int)
  (lambda (x xs k)
    (cond ((null? xs) -1) ((string=? x (car xs)) k) (else (str-index x (cdr xs) (+ k 1))))))
(define outside-worlds (->* (strs int) strs)
  (lambda (ns k)
    (if (null? ns)
        nil
        (cons (string-append "o" (int->string k)) (outside-worlds (cdr ns) (+ k 1))))))
(define outside-types (->* (strs int) strs)
  (lambda (ns k)
    (if (null? ns)
        nil
        (cons (string-append "(m-code o" (int->string k) ")") (outside-types (cdr ns) (+ k 1))))))
(define template-name? (->* (string) bool)
  (lambda (x)
    (or (not (null? (param-of x (get el-params)))) (str-in? x (get el-own-names))
        (str-in? x (get el-outside)))))
(define names-clashing (->* (said-params) strs)
  (lambda (ps)
    (cond ((null? ps) nil)
          ((template-name? (extract (car ps) 1)) (list (extract (car ps) 1)))
          (else (names-clashing (cdr ps))))))
(define said-named? (->* (string said-params) bool)
  (lambda (x ps)
    (and (not (null? ps)) (or (string=? x (extract (car ps) 1)) (said-named? x (cdr ps))))))
(define outside-of (->* (strs said-params strs) strs)
  (lambda (xs ps out)
    (cond ((null? xs) out)
          ((and (template-name? (car xs)) (not (said-named? (car xs) ps))
                (not (str-in? (car xs) out)))
           (outside-of (cdr xs) ps (append out (list (car xs)))))
          (else (outside-of (cdr xs) ps out)))))
(define sub-pair? (->* (string string (listof (tupleof string string) acyclic)) bool)
  (lambda (a b ps)
    (and (not (null? ps))
         (or (and (string=? a (extract (car ps) 1)) (string=? b (extract (car ps) 2)))
             (sub-pair? a b (cdr ps))))))
(define sym-names (->* ((listof symbol acyclic)) strs)
  (lambda (ss) (if (null? ss) nil (cons (§symbol->string (car ss)) (sym-names (cdr ss))))))
;; Of the clause's parameters `ps`, those not groups `gs`'s; and the groups in scope. A group's
;; parameter is one of the last, one each, in order (`groups-params`), whatever its name.
(define-type typed-params (listof (tupleof string ty) acyclic))
(define ungrouped (->* (typed-params groups) typed-params)
  (lambda (ps gs) (if (= (ps-count ps) (gs-count gs)) nil (cons (car ps) (ungrouped (cdr ps) gs)))))
(define scoped (->* (typed-params groups) scopes)
  (lambda (ps gs)
    (cond ((null? gs) nil)
          ((> (ps-count ps) (gs-count gs)) (scoped (cdr ps) gs))
          (else (cons (tuple (extract (car ps) 1) (extract (car ps) 2) (extract (car gs) 4)
                             (sym-names (extract (car gs) 3)))
                      (scoped (cdr ps) (cdr gs)))))))
(define ps-count (->* (typed-params) int) (lambda (ps) (if (null? ps) 0 (+ 1 (ps-count (cdr ps))))))
(define gs-count (->* (groups) int) (lambda (gs) (if (null? gs) 0 (+ 1 (gs-count (cdr gs))))))
(define desc-binds
  (list "poly" "dlambda" "mu" "dletrec" "moduleof" "select" "globals" "restrict" "load-moduleof"
        "load-input-moduleof" "requires" "ensures"))
(define descs-key "(mu (oneof () (type . #0)))")
(define item-names (->* (syns-a) strs)
  (lambda (items)
    (cond ((null? items) nil)
          ((syn-symbol? (car items))
           (cons (§symbol->string (syn-symbol (car items))) (item-names (cdr items))))
          (else (item-names (cdr items))))))
(define label-part? (->* (syn) bool)
  (lambda (x)
    (and (syn-symbol? x)
         (let ((p (param-of (§symbol->string (syn-symbol x)) (get el-params))))
           (and (not (null? p)) (= (extract (car p) 1) 2))))))
(define length (->* (strs) int) (lambda (xs) (length-onto xs 0)))
(define length-onto (->* (strs int) int)
  (lambda (xs k) (if (null? xs) k (length-onto (cdr xs) (+ k 1)))))
(define any-of? (->* (symbol (listof pending acyclic)) bool)
  (lambda (n ps)
    (and (not (null? ps)) (or (symbol=? n (extract (car ps) 1)) (any-of? n (cdr ps))))))
(define ones-of (->* (symbol (listof pending acyclic)) (listof pending acyclic))
  (lambda (n ps)
    (cond ((null? ps) nil)
          ((symbol=? n (extract (car ps) 1)) (cons (car ps) (ones-of n (cdr ps))))
          (else (ones-of n (cdr ps))))))
(define others-of (->* (symbol (listof pending acyclic)) (listof pending acyclic))
  (lambda (n ps)
    (cond ((null? ps) nil)
          ((symbol=? n (extract (car ps) 1)) (others-of n (cdr ps)))
          (else (cons (car ps) (others-of n (cdr ps)))))))
(define scope-at (->* (scopes int) scope)
  (lambda (gs k) (if (= k 0) (car gs) (scope-at (cdr gs) (- k 1)))))
(define scopes-but (->* (scopes int) scopes)
  (lambda (gs k) (if (= k 0) (cdr gs) (cons (car gs) (scopes-but (cdr gs) (- k 1))))))
;;; ------------------------------------------------------------ own binders, by their scope

;; Own binder `n`'s name, its own binder's world `own`: `n` but where an own binder's parameter,
;; a part or one from outside has it, then `n/own`, again till none has (`own_binder`).
(define own-var (->* (string string) string)
  (lambda (n own) (if (var-taken? n) (own-var (string-append n "/" own) own) n)))
(define var-taken? (->* (string) bool)
  (lambda (v) (or (own-var-in? (user-var v) (get el-own)) (param-named? v (get el-params))
                  (str-in? v (get el-outside)))))
(define own-var-in? (->* (string owns) bool)
  (lambda (v os)
    (and (not (null? os)) (or (string=? v (extract (car os) 2)) (own-var-in? v (cdr os))))))
(define param-named? (->* (string (listof (tupleof string ty) acyclic)) bool)
  (lambda (v ps)
    (and (not (null? ps)) (or (string=? v (extract (car ps) 1)) (param-named? v (cdr ps))))))
(define own-count (->* (owns) int)
  (lambda (os) (if (null? os) 0 (+ 1 (own-count (cdr os))))))
(define owns-named (->* (string bool owns) owns)
  (lambda (n d os)
    (cond ((null? os) nil)
          ((own-in-ns? (car os) n d) (cons (car os) (owns-named n d (cdr os))))
          (else (owns-named n d (cdr os))))))
;; Whether own binder `o` is named `n` among descriptions' names if `d`, else values': a place's
;; among both.
(define own-in-ns? (->* (own string bool) bool)
  (lambda (o n d)
    (and (string=? (extract o 1) n)
         (or (string=? (extract o 6) "pbinder")
             (if d (string=? (extract o 6) "dbinder") (not (string=? (extract o 6) "dbinder")))))))
;; The own binder whose own world is `w`, in a list of one.
(define own-at-world (->* (string) owns) (lambda (w) (own-world-in w (get el-own))))
;; How many of `xs` there are, onto `k`; those of `xs` in `ys`.
(define entry-count (->* ((listof entry acyclic) int) int)
  (lambda (xs k) (if (null? xs) k (entry-count (cdr xs) (+ k 1)))))
(define ty-count (->* ((listof ty acyclic) int) int)
  (lambda (xs k) (if (null? xs) k (ty-count (cdr xs) (+ k 1)))))
(define only-in (->* (strs strs) strs)
  (lambda (xs ys)
    (cond ((null? xs) nil)
          ((str-in? (car xs) ys) (cons (car xs) (only-in (cdr xs) ys)))
          (else (only-in (cdr xs) ys)))))
;; Whether a loop's worlds `hs`, wanted where `tws` (or along a chain, at `at`, `to`) are, is
;; under the template's own binder, its worlds from outside it (`elaborate.rs`'s `ellipsis`).
(define loop-under-own? (->* (strs strs bool string string) bool)
  (lambda (hs tws chain at to)
    (and (not (null? hs)) (not (null? tws))
         (or (let ((a (world-found (car hs)))
                   (b (world-found (if (and chain (string=? (world-found (car tws)) at)) to
                                       (car tws)))))
               (and (not (var? a)) (not (var? b)) (not (string=? a b))
                    (not (null? (own-at-world a)))))
             (loop-under-own? (cdr hs) (cdr tws) chain at to)))))
(define own-world-in (->* (string owns) owns)
  (lambda (w os)
    (cond ((null? os) nil) ((string=? w (extract (car os) 4)) (list (car os)))
          (else (own-world-in w (cdr os))))))
;; A step from a world back to the one before it: the binder between them, its sort (`own` a
;; template's own binder), the world before and the world after.
(define-type step (tupleof term string string string))
(define-type steps (listof step acyclic))
;; The own binder named `name` in scope at world `w`, the innermost (`elaborate.rs`'s `scope`):
;; found by the worlds from `w` back, each made by a binder from the one before, until the own
;; binder's: 1, it, and the steps (the one nearest it first). Where the worlds do not lead to it,
;; the one own binder of its name, if one, of no steps known; 2 if more; 0 if none. Of
;; descriptions' names if `d`, else values': a binder of the other only a step.
(define-type found-own (tupleof int own bool steps))
(define scope-of (->* (string string bool) found-own)
  (lambda (name w d) (scope-walk name (world-found w) nil d)))
(define scope-walk (->* (string string steps bool) found-own)
  (lambda (name at sts d)
    (if (var? at)
        (scope-named name d)
        (let ((o (own-at-world at)) (l (loop-world at)))
          (cond
            ;; Where a repetition is, or where the list ends: on from where the loop starts, by
            ;; no binder known.
            ((not (null? l))
             (let ((f (scope-of name (extract (car l) 5) d)))
               (if (= (extract f 1) 1) (tuple 1 (extract f 2) #f (the steps nil)) f)))
            ((and (not (null? o)) (own-in-ns? (car o) name d)) (tuple 1 (car o) #t sts))
            ((not (null? o))
             (scope-walk name (world-found (extract (car o) 3))
                         (cons (tuple (t-var (extract (car o) 2)) "own" (extract (car o) 3) at)
                               sts)
                         d))
            (else
              (let ((m (made-in at (get el-params))))
                (if (null? m)
                    (scope-named name d)
                    (scope-walk name (world-found (extract (car m) 3)) (cons (car m) sts)
                                d)))))))))
(define scope-named (->* (string bool) found-own)
  (lambda (name d)
    (let ((os (owns-named name d (get el-own))) (none (tuple "" "" "" "" "" "")))
      (cond ((null? os) (tuple 0 none #f (the steps nil)))
            ((null? (cdr os)) (tuple 1 (car os) #f (the steps nil)))
            (else (tuple 2 none #f (the steps nil)))))))
;; The use's binder of `ps` whose world after it is `n`, a step back, in a list of one.
(define made-in (->* (string (listof (tupleof string ty) acyclic)) steps)
  (lambda (n ps)
    (if (null? ps)
        nil
        (let* ((p (extract (car ps) 1)) (t (extract (car ps) 2)) (ws (extract t 3)))
          (if (and (= (extract t 1) 0)
                   (or (string=? (extract t 2) "binder") (mac-word? (extract t 2)))
                   (= (length ws) 2) (string=? (world-found (car (cdr ws))) n))
              (let ((l (lifted-of p (get el-lifted))))
                (list (if (null? l)
                          (tuple (user p) (extract t 2) (car ws) (car (cdr ws)))
                          (tuple (extract (car l) 3) (extract t 2) (extract (car l) 2)
                                 (car (cdr ws))))))
              (made-in n (cdr ps)))))))
(define lifted-of
  (->* (string (listof (tupleof string string term) acyclic))
       (listof (tupleof string string term) acyclic))
  (lambda (n ls)
    (cond ((null? ls) nil) ((string=? n (extract (car ls) 1)) (list (car ls)))
          (else (lifted-of n (cdr ls))))))
;; That a world is in own binder `o`'s scope, by steps `sts` if `known` (`m-in`); else of `o`'s own
;; world, for the checker to say.
(define evidence (->* (own bool steps) term)
  (lambda (o known sts)
    (let ((f (extract o 4)))
      (evidence-onto f (if known sts (the steps nil))
                     (t-app "m-in-refl" (list f) (the terms nil))))))
(define evidence-onto (->* (string steps term) term)
  (lambda (f sts ev)
    (if (null? sts)
        ev
        (let* ((st (car sts)) (sort (extract st 2))
               (ctor (cond ((string=? sort "own") "m-in-own")
                           ((string=? sort "binder") "m-in-binder")
                           (else (string-append "m-in-" sort)))))
          (evidence-onto f (cdr sts)
                         (t-app ctor (list f (extract st 3) (extract st 4))
                                (list (extract st 1) ev)))))))
;; Whether code of world `have` may be placed in `want`: one world, or one proposed yet, or through
;; the template's own binders after it.
(define reaches? (->* (string string) bool)
  (lambda (have want) (reach-from (world-found have) (world-found want))))
(define reach-from (->* (string string) bool)
  (lambda (h w)
    (or (string=? w h) (var? w) (var? h)
        (let ((o (own-at-world w)) (l (loop-world w)))
          (if (not (null? l))
              (reach-from h (world-found (extract (car l) 5)))
              (and (not (null? o)) (reach-from h (world-found (extract (car o) 3)))))))))
;; The own binder's loop (`el-loops-at`) where a repetition is at world `w`, or where its list
;; ends, in a list of one.
(define loop-world (->* (string) (listof loop-at acyclic))
  (lambda (w) (loop-world-in w (get el-loops-at))))
(define loop-world-in (->* (string (listof loop-at acyclic)) (listof loop-at acyclic))
  (lambda (w ls)
    (cond ((null? ls) nil)
          ((or (and (extract (car ls) 7) (string=? (extract (car ls) 3) w))
               (string=? (extract (car ls) 4) w))
           (list (car ls)))
          (else (loop-world-in w (cdr ls))))))
;; Whether use's binder `x`, of world `have` after it, is referred to at `want` past only binders
;; of its own rib (and the template's own): Herman's rib, whose names are one each; not yet here.
(define within-rib? (->* (string string string) bool)
  (lambda (x have want)
    (let ((r (rib-of x)))
      (and (not (null? r))
           (rib-walk (world-found (car r)) (world-found have) (world-found want))))))
(define rib-walk (->* (string string string) bool)
  (lambda (rib h w)
    (cond
      ((string=? w h) #t)
      ((var? w) #f)
      (else
        (let ((o (own-at-world w)))
          (if (not (null? o))
              (rib-walk rib h (world-found (extract (car o) 3)))
              (let ((b (binder-after w (get el-params))))
                (and (not (null? b))
                     (let ((r (rib-of (extract (car b) 1))))
                       (and (not (null? r)) (string=? (world-found (car r)) rib)
                            (rib-walk rib h (world-found (extract (car b) 2)))))))))))))
(define rib-of (->* (string) strs)
  (lambda (x) (rib-in x (get el-rib-of))))
(define rib-in (->* (string (listof (tupleof string string) acyclic)) strs)
  (lambda (x rs)
    (cond ((null? rs) nil) ((string=? x (extract (car rs) 1)) (list (extract (car rs) 2)))
          (else (rib-in x (cdr rs))))))
;; The use's binder (not a macro's) of `ps` whose world after it is `w`: its name and the world
;; before it, in a list of one.
(define binder-after
  (->* (string (listof (tupleof string ty) acyclic)) (listof (tupleof string string) acyclic))
  (lambda (w ps)
    (if (null? ps)
        nil
        (let* ((t (extract (car ps) 2)) (ws (extract t 3)))
          (if (and (= (extract t 1) 0) (string=? (extract t 2) "binder") (= (length ws) 2)
                   (string=? (world-found (car (cdr ws))) w))
              (list (tuple (extract (car ps) 1) (car ws)))
              (binder-after w (cdr ps)))))))
;; Code `t` of world `have`, where code of `want` is wanted: the same world; or, `want` a template's
;; own world after it, weakened through each own binder between them. Else left, for the checker to
;; refuse.
(define weakened (->* (term string string) term)
  (lambda (t have want)
    (let ((h (world-found have)) (w (world-found want)))
      (if (or (string=? h w) (var? w) (var? h))
          (begin (unify! have want) t)
          (let ((o (own-at-world w)))
            (if (null? o)
                (loop-lifted t have w)
                (t-app "m-weaken" (list (extract (car o) 3) (extract (car o) 4))
                       (list (t-var (extract (car o) 2))
                             (weakened t have (extract (car o) 3))))))))))
;; Code `t` of `have` where code of `w` is wanted, where a repetition of an own binder's loop is or
;; where its list ends: from where the loop starts, by its lift, if it reaches; else `t`.
(define loop-lifted (->* (term string string) term)
  (lambda (t have w)
    (let ((l (loop-world w)))
      (cond
        ((null? l) t)
        ((not (reaches? have (extract (car l) 5)))
         (begin (if (string=? (get el-not-yet) "")
                    (set el-not-yet
                         (if (string=? (extract (car l) 2) "")
                             (string-append "code from before a list of a use's binders by "
                                            "ellipsis, placed past them under the template's own "
                                            "binder: not yet")
                             (string-append "code of a template's own binder under an ellipsis, "
                                            "placed past the binders of the repetitions after it: "
                                            "not yet")))
                    #u)
                t))
        (else (t-app (string-append (if (and (extract (car l) 7) (string=? (extract (car l) 3) w))
                                        "§lift" "§lifte")
                                    (extract (car l) 1))
                     (the strs nil) (list (weakened t have (extract (car l) 5)))))))))
;; A reference `r` to a use's binder of a macro of the `k`th signature, of world `have`, where one
;; of `want` is wanted: the same world, or through the template's own binders after it, in a list
;; of one; none else.
(define mref-weakened (->* (term string string string) terms)
  (lambda (r k have want)
    (let ((h (world-found have)) (w (world-found want)))
      (if (or (string=? h w) (var? w) (var? h))
          (begin (unify! have want) (list r))
          (let ((o (own-at-world w)))
            (if (null? o)
                nil
                (let ((inner (mref-weakened r k have (extract (car o) 3))))
                  (if (null? inner)
                      nil
                      (list (t-app (string-append "m-weaken-mref" k)
                                   (list (extract (car o) 3) (extract (car o) 4))
                                   (list (t-var (extract (car o) 2)) (car inner))))))))))))
;; A use's binder `t`, of sort `h`, from world `have`, placed at `want`, a template's own world
;; after it, the world after it `after`: through each own binder between, in a list of one; none if
;; `want` is no such world.
(define binder-lifted (->* (term string string string string) terms)
  (lambda (t h have want after)
    (let ((hv (world-found have)) (w (world-found want)))
      (if (string=? hv w)
          (list t)
          (let ((o (if (var? w) nil (own-at-world w))))  ; where it starts not known, before them
            (if (null? o)
                (if (and (var? hv) (not (var? w))) (begin (unify! have want) (list t)) nil)
                (let ((inner (binder-lifted t h have (extract (car o) 3) after)))
                  (if (null? inner)
                      nil
                      (list (t-app (if (string=? h "binder")
                                       "m-weaken-binder"
                                       (string-append "m-weaken-" h))
                                   (list (extract (car o) 3) (extract (car o) 4) after)
                                   (list (t-var (extract (car o) 2)) (car inner))))))))))))
;;; ------------------------------------------------------------ binders of macros (step 2g)

(define clauses-deltas (->* (inner-clauses) (listof int acyclic))
  (lambda (cs) (if (null? cs) nil (append (binder-deltas (car cs)) (clauses-deltas (cdr cs))))))
(define found-deltas (->* ((listof (tupleof int int string inner-clauses) acyclic))
                          (listof int acyclic))
  (lambda (es)
    (if (null? es)
        nil
        (append (clauses-deltas (extract (car es) 4)) (found-deltas (cdr es))))))
(define deltas-in (->* ((listof (tupleof string int) acyclic)) (listof int acyclic))
  (lambda (bs) (if (null? bs) nil (cons (extract (car bs) 2) (deltas-in (cdr bs))))))
(define binder-deltas (->* (pending) (listof int acyclic))
  (lambda (p) (deltas-in (macro-binders (extract p 10) (extract p 11)))))
;; The δs of the binders of macros of signatures (step 2g) of the macros clause `p`'s template
;; defines, then of its own.
(define clause-deltas (->* (pending) (listof int acyclic))
  (lambda (p) (append (found-deltas (get inner-found)) (binder-deltas p))))
(define ribbed! (->* (syns-a string) unit)
  (lambda (parts h)
    (if (null? parts)
        #u
        (begin
          (if (syn-symbol? (car parts))
              (let* ((n (§symbol->string (syn-symbol (car parts))))
                     (p (param-of n (get el-params))))
                (if (and (not (null? p)) (sort-ty? (car p) "binder"))
                    (set el-rib-of (cons (tuple n h) (get el-rib-of)))
                    #u))
              #u)
          (ribbed! (cdr parts) h)))))
;; The sort of the macro a use's binder `x` binds, `macI`, in a list of one; none if not one.
(define binder-mac (->* (syn) strs)
  (lambda (x)
    (let ((p (if (syn-symbol? x) (param-of (§symbol->string (syn-symbol x)) (get el-params)) nil)))
      (if (and (not (null? p)) (= (extract (car p) 1) 0) (mac-word? (extract (car p) 2)))
          (list (extract (car p) 2))
          nil))))
(define mac-entry-of (->* (string (listof entry acyclic)) (listof entry acyclic))
  (lambda (k es)
    (cond ((null? es) nil)
          ((and (= (extract (car es) 1) 4) (string=? (int->string (extract (car es) 3)) k))
           (list (car es)))
          (else (mac-entry-of k (cdr es))))))
;; The sort of the macro binder `h` names where `w` is, if it names one, in a list of one: a use's,
;; or the innermost own binder of its name there.
(define mac-of (->* (string string) strs)
  (lambda (h w)
    (let ((p (param-of h (get el-params))))
      (cond ((not (null? p))
             (if (and (= (extract (car p) 1) 0) (mac-word? (extract (car p) 2)))
                 (list (extract (car p) 2))
                 nil))
            (else (let ((f (scope-of h w #f)))
                    (if (and (= (extract f 1) 1) (not (string=? (extract (extract f 2) 5) "")))
                        (list (extract (extract f 2) 5))
                        nil)))))))
;; Own binders `os`, the last, if named `n`, binding a macro of sort `h`.
(define mac-marked (->* (string string owns) owns)
  (lambda (n h os)
    (cond ((null? os) nil)
          ((and (null? (cdr os)) (string=? n (extract (car os) 1)))
           (list (tuple n (extract (car os) 2) (extract (car os) 3) (extract (car os) 4) h
                        (extract (car os) 6))))
          (else (cons (car os) (mac-marked n h (cdr os)))))))
(define rigid-apart? (->* (strs strs) bool)
  (lambda (ws vs)
    (and (not (null? ws)) (not (null? vs))
         (or (let ((x (world-found (car ws))) (y (world-found (car vs))))
               (and (not (var? x)) (not (var? y)) (not (string=? x y))))
             (rigid-apart? (cdr ws) (cdr vs))))))
;; Whether a use's binder of a macro, of type `t`, is bound where its signature's rib does not have
;; it: a rib's order the pattern's, which the template need not keep.
(define mac-misbound? (->* (ty ty) bool)
  (lambda (t want)
    (and (= (extract t 1) 0) (= (extract want 1) 0) (mac-word? (extract t 2))
         (string=? (extract t 2) (extract want 2))
         (rigid-apart? (extract t 3) (extract want 3))
         (null? (own-at-world (world-found (car (extract want 3))))))))
;; A use's binder `n` of a macro at a use's head: a reference, of the world just after it, through
;; the template's own binders.
(define mac-param-ref (->* (string ty ty) term)
  (lambda (n t want)
    (let* ((h (extract t 2)) (ws (extract t 3)) (k (substring h 3 (string-length h)))
           (r (mref-weakened (t-app (string-append "m-" h "-ref") ws (list (user n))) k
                             (car (cdr ws)) (car (extract want 3)))))
      (if (null? r)
          (no! (string-append "`" n "`, a use's binder of a macro, used where its signature's rib "
                              "does not have it: not yet"))
          (car r)))))
;; Whether parameter type `t`, a use's binder of a macro, is wanted as a use's head (`mrefI`).
(define mac-head? (->* (ty ty) bool)
  (lambda (t want)
    (and (= (extract t 1) 0) (= (extract want 1) 0) (mac-word? (extract t 2))
         (mref-word? (extract want 2))
         (string=? (substring (extract t 2) 3 (string-length (extract t 2)))
                   (substring (extract want 2) 4 (string-length (extract want 2)))))))
(define past-use? (->* (steps) bool)
  (lambda (sts)
    (and (not (null? sts))
         (or (not (string=? (extract (car sts) 2) "own")) (past-use? (cdr sts))))))
;;; ------------------------------------------------------------ a clause's parameters and worlds

;; The clause's parameters typed; where a binder starts, of one bound nowhere a part is
;; (`loose`), proposed: the world after it is its own.
(define clause-params (->* (said-params families strs) (listof (tupleof string ty) acyclic))
  (lambda (ps fs loose)
    (if (null? ps)
        nil
        (let* ((n (extract (car ps) 1)) (t (ty-of (extract (car ps) 2) fs))
               (t (cond ((and (str-in? n loose) (= (extract t 1) 0))
                         (tuple 0 (extract t 2) (cons (fresh!) (cdr (extract t 3)))))
                        ((and (str-in? n loose) (= (extract t 1) 1) (= (length (extract t 3)) 3))
                         (tuple 1 (extract t 2) (list (car (extract t 3)) (fresh!)
                                                      (car (cdr (cdr (extract t 3)))))))
                        (else t))))
          (cons (tuple n t) (clause-params (cdr ps) fs loose))))))
(define lib-tys (->* ((listof (tupleof string ty) acyclic)) strs)
  (lambda (ps) (if (null? ps) nil (cons (lib-ty (extract (car ps) 2)) (lib-tys (cdr ps))))))
(define names-of (->* ((listof (tupleof string ty) acyclic)) strs)
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 1) (names-of (cdr ps))))))
(define typed (->* (strs) strs)
  (lambda (ws) (if (null? ws) nil (cons (string-append "(" (car ws) " type)") (typed (cdr ws))))))
;; The clause's worlds `ws`, then each its types' worlds have that is not among them.
(define worlds-all (->* (strs (listof (tupleof string ty) acyclic) ty) strs)
  (lambda (ws ps r)
    (let ((ts (append (tys-of ps) (list r))))
      (worlds-onto ws ts))))
(define tys-of (->* ((listof (tupleof string ty) acyclic)) (listof ty acyclic))
  (lambda (ps) (if (null? ps) nil (cons (extract (car ps) 2) (tys-of (cdr ps))))))
(define worlds-onto (->* (strs (listof ty acyclic)) strs)
  (lambda (ws ts)
    (if (null? ts)
        ws
        (worlds-onto (if (< (extract (car ts) 1) 2)
                         (append ws (not-in (type-worlds (extract (car ts) 3)) ws))
                         ws)
                     (cdr ts)))))
;; Of `xs`, those not in `ys`, each once, in order.
(define not-in (->* (strs strs) strs)
  (lambda (xs ys)
    (cond ((null? xs) nil)
          ((str-in? (car xs) ys) (not-in (cdr xs) ys))
          (else (cons (car xs) (not-in (cdr xs) (cons (car xs) ys)))))))
;; Whether an own binder's world is in one of types `ts`.
(define own-in-types? (->* ((listof ty acyclic)) bool)
  (lambda (ts)
    (and (not (null? ts))
         (or (and (< (extract (car ts) 1) 2) (own-in-worlds? (extract (car ts) 3)))
             (own-in-types? (cdr ts))))))
(define own-in-worlds? (->* (strs) bool)
  (lambda (ws)
    (and (not (null? ws))
         (or (not (null? (own-at-world (world-found (car ws)))))
             (own-in-worlds? (cdr ws))))))
;; Term `t`, each own binder of `os` (the last first) made around it.
(define freshes (->* (owns term) term)
  (lambda (os t)
    (cond
      ((null? os) t)
      ;; One made in each repetition, there.
      ((str-in? (extract (car os) 4) (get el-looped)) (freshes (cdr os) t))
      (else
        (freshes (cdr os)
                 (t-fresh (extract (car os) 2) (extract (car os) 3) (extract (car os) 4) t))))))
(define params-why (->* (said-params families) string)
  (lambda (ps fs)
    (if (null? ps)
        ""
        (let ((w (extract (lib-type (extract (car ps) 2) fs) 2)))
          (if (null? w) (params-why (cdr ps) fs) (car w))))))
(define drivers-of (->* (scopes strs int) (listof int acyclic))
  (lambda (gs names k)
    (cond ((null? gs) nil)
          ((driving? (extract (car gs) 4) names)
           (cons k (drivers-of (cdr gs) names (+ k 1))))
          (else (drivers-of (cdr gs) names (+ k 1))))))
(define driving? (->* (strs strs) bool)
  (lambda (vs names)
    (and (not (null? vs))
         (or (and (str-in? (car vs) names) (null? (param-of (car vs) (get el-params))))
             (driving? (cdr vs) names)))))
(define same-names (->* (int (listof (tupleof string string) acyclic) int) strs)
  (lambda (n ss k)
    (if (null? ss)
        nil
        (cons (string-append "q" (int->string n) "_" (int->string k))
              (same-names n (cdr ss) (+ k 1))))))
(define last-param (->* (said-params) (tupleof string string))
  (lambda (ps) (if (null? (cdr ps)) (car ps) (last-param (cdr ps)))))
;; A member's signature's first part, its imports and exports taken off; none if not a pair.
(define member-car (->* (sty) (listof sty acyclic))
  (lambda (t)
    (tagcase t
      (s-import (u b) (member-car u)) (s-export (u b) (member-car u))
      (s-pair (a d) (list a)) (else y nil))))

;;; ------------------------------------------------------------ placed once, and descriptions

;; A use's description or place binder `n`, of type `t`, referred to where a description `want`
;; is wanted.
(define dref (->* (string ty ty) term)
  (lambda (n t want)
    (let ((a (world-found (car (cdr (extract t 3))))) (b (world-found (car (extract want 3)))))
      (begin
        (if (and (not (var? a)) (not (var? b)) (not (string=? a b)) (string=? (get el-not-yet) "")
                 (or (not (null? (own-at-world b))) (loop-world? b)))
            (set el-not-yet (string-append "`" n "`, a use's binder referred to in a description "
                                           (if (null? (own-at-world b))
                                               "past the binders of a list by ellipsis"
                                               "under the template's own binder")
                                           ": not yet"))
            #u)
        (unify! (car (cdr (extract t 3))) (car (extract want 3)))
        (t-app (if (sort-ty? t "dbinder") "m-dref" "m-pdref") (extract t 3) (list (user n)))))))
;; Whether world `w` is one a loop makes (`elaborate.rs`'s `loop_world`).
(define loop-world? (->* (string) bool)
  (lambda (w)
    (and (> (string-length w) 1) (digits? w 1)
         (let ((c (string-ref w 0))) (or (char=? c #\i) (char=? c #\j) (char=? c #\e))))))
(define digits? (->* (string int) bool)
  (lambda (w k)
    (or (= k (string-length w))
        (and (char-numeric? (string-ref w k)) (digits? w (+ k 1))))))
;; Whether syntax `s` mentions a use's description or place binder, or a template's own.
(define mentions-dref? (->* (syn) bool)
  (lambda (s)
    (if (syn-symbol? s)
        (let* ((n (§symbol->string (syn-symbol s))) (p (param-of n (get el-params))))
          (or (and (not (null? p)) (or (sort-ty? (car p) "dbinder") (sort-ty? (car p) "pbinder")))
              (str-in? n (get el-own-dnames))))
        (let ((p (split s)))
          (and (not (null? p)) (or (mentions-dref? (car p)) (mentions-dref? (car (cdr p)))))))))
;; The pattern variables placed once at most (`elaborate.rs`'s `affine`), and how many `many` parts
;; of the constructors applied are around what is elaborated, where none of them may be placed.
(define el-affine (ref (listof (tupleof string int) acyclic) rs) (new nil))
(define el-in-many (ref int rs) (new 0))
(define affine-in? (->* (string (listof (tupleof string int) acyclic)) bool)
  (lambda (n as) (>= (affine-depth n as) 0)))
(define affine-depth (->* (string (listof (tupleof string int) acyclic)) int)
  (lambda (n as)
    (cond ((null? as) -1) ((string=? n (extract (car as) 1)) (extract (car as) 2))
          (else (affine-depth n (cdr as))))))
;; Why the clause is not elaborated, `el-why`, as said: a refusal as it is (`refused: …`).
(define why-said (->* (string) string)
  (lambda (w)
    (if (and (>= (string-length w) 9) (string=? (substring w 0 9) "refused: "))
        w
        (string-append "not elaborated: " w))))
;; For each part `fits` finds of signature `t`, in order, whether the signature says it is `many`
;; (`elaborate.rs`'s `many_parts`).
(define many-flags (->* (sty) (listof bool acyclic))
  (lambda (t)
    (tagcase t
      (s-pair (a d) (append (many-flags a) (many-flags d)))
      (s-import (u b) (many-flags u))
      (s-export (u b) (many-flags u))
      (s-nil () nil)
      (s-literal (w) nil)
      (s-mark (w k) nil)
      (s-many (u) (list #t))
      (else y (list #f)))))
;; Template `s`, at `depth` ellipses, its placements of the pattern variables `as` names, those
;; placed before `uses`: why one is refused (placed under more ellipses than its pattern has it,
;; or twice), "" if none is; and the uses after (`elaborate.rs`'s `placed_once`). A vector is not
;; looked into.
(define placed-once (->* (syn int (listof (tupleof string int) acyclic) strs) (tupleof string strs))
  (lambda (s depth as uses)
    (if (syn-symbol? s)
        (let* ((name (§symbol->string (syn-symbol s))) (d (affine-depth name as)))
          (cond ((< d 0) (tuple "" uses))
                ((> depth d)
                 (tuple (string-append "refused: `" name "` is placed under more ellipses than "
                                       "the pattern has it, so in each repetition, and an "
                                       "expression in it may do something each time it runs: "
                                       "its signature says `(many …)` if it may")
                        uses))
                ((str-in? name uses)
                 (tuple (string-append "refused: `" name "` is placed twice, and an expression in "
                                       "it may do something each time it runs: its signature "
                                       "says `(many …)` if it may")
                        uses))
                (else (tuple "" (cons name uses)))))
        (if (tagcase s (vec (i d a b x) #t) (else y #f))
            (tuple "" uses)
            (placed-in s depth as uses)))))
(define placed-in (->* (syn int (listof (tupleof string int) acyclic) strs) (tupleof string strs))
  (lambda (s depth as uses)
    (let ((p (split s)))
      (if (null? p)
          (tuple "" uses)
          (let* ((k (dots-after (car (cdr p)) 0)) (rest (dots-past (car (cdr p))))
                 (r (placed-once (car p) (+ depth k) as uses)))
            (cond ((not (string=? (extract r 1) "")) r)
                  ((syn-symbol? rest) (placed-once rest depth as (extract r 2)))
                  (else (placed-in rest depth as (extract r 2)))))))))
;; How many `...` begin list `d`, after `k`; and what is past them.
(define dots-after (->* (syn int) int)
  (lambda (d k)
    (let ((p (split d)))
      (if (and (not (null? p)) (syn-symbol? (car p))
               (string=? (§symbol->string (syn-symbol (car p))) "..."))
          (dots-after (car (cdr p)) (+ k 1))
          k))))
(define dots-past (->* (syn) syn)
  (lambda (d)
    (let ((p (split d)))
      (if (and (not (null? p)) (syn-symbol? (car p))
               (string=? (§symbol->string (syn-symbol (car p))) "..."))
          (dots-past (car (cdr p)))
          d))))
;; Parts `ps` of a form of signature `t`: each its signature says is a tag or label a keyword, or a
;; pattern variable, as Herman's aligner has it (`elaborate.rs`'s `labels_written`).
(define labels-written! (->* (sty syns-a) unit)
  (lambda (t ps)
    (let ((ls (label-flags t)))
      (if (invariant-said? ps ls 0)
          (begin (no! "refused: a template's `define-generative` has no `#:invariant` yet") #u)
          (labels-each! ps ls)))))
(define labels-each! (->* (syns-a (listof bool acyclic)) unit)
  (lambda (ps ls)
    (cond ((or (null? ps) (null? ls) (not (el-ok?))) #u)
          ((not (car ls)) (labels-each! (cdr ps) (cdr ls)))
          ((syn-keyword? (car ps)) (labels-each! (cdr ps) (cdr ls)))
          ((and (syn-symbol? (car ps)) (given? (car ps))) (labels-each! (cdr ps) (cdr ls)))
          ((syn-symbol? (car ps))
           (begin (no! (string-append "refused: a tag or label in a template is a keyword: `#:"
                                      (syn-name (car ps)) "`, not `" (syn-name (car ps)) "`"))
                  #u))
          (else (begin (no! (string-append "refused: `" (show-syn (car ps))
                                           "` is not a tag or label"))
                       #u)))))
(define label-flags (->* (sty) (listof bool acyclic))
  (lambda (t)
    (tagcase t
      (s-pair (a d) (append (label-flags a) (label-flags d)))
      (s-import (u b) (label-flags u))
      (s-export (u b) (label-flags u))
      (s-nil () nil)
      (s-literal (w) nil)
      (s-mark (w k) nil)
      (s-label () (list #t))
      (else y (list #f)))))
;; Whether name `s` is a pattern variable's, of the clause's or a group's.
(define given? (->* (syn) bool)
  (lambda (s)
    (let ((n (§symbol->string (syn-symbol s))))
      (or (not (null? (param-of n (get el-params)))) (group-var? n (get el-groups))))))
;; Description `s` the template writes: each `moduleof`'s labels in it keywords, or pattern
;; variables (`elaborate.rs`'s `moduleof_labels`); refused if not.
(define labels-in-desc! (->* (syn) unit)
  (lambda (s)
    (let ((w (moduleof-labels s)))
      (if (string=? w "") #u (begin (no! w) #u)))))
(define moduleof-labels (->* (syn) string)
  (lambda (s)
    (tagcase s
      (lst (items d a b x)
        (let ((here (if (and (not (null? items)) (syn-symbol? (car items))
                             (string=? (syn-name (car items)) "moduleof"))
                        (moduleof-items (cdr items))
                        "")))
          (if (string=? here "") (moduleof-labels-each items) here)))
      (else y ""))))
(define moduleof-labels-each (->* (syns-a) string)
  (lambda (xs)
    (if (null? xs)
        ""
        (let ((w (moduleof-labels (car xs))))
          (if (string=? w "") (moduleof-labels-each (cdr xs)) w)))))
(define moduleof-items (->* (syns-a) string)
  (lambda (ms)
    (if (null? ms)
        ""
        (let ((parts (tagcase (car ms) (lst (items d a b x) items) (else y nil))))
          (if (< (len parts) 2)
              (moduleof-items (cdr ms))
              (let* ((p1 (nth parts 1))
                     (binds (and (syn-symbol? (car parts))
                                 (or (string=? (syn-name (car parts)) "abs")
                                     (string=? (syn-name (car parts)) "desc")))))
                (cond ((syn-keyword? p1) (moduleof-items (cdr ms)))
                      ((and (syn-symbol? p1) (given? p1)) (moduleof-items (cdr ms)))
                      ((not (syn-symbol? p1))
                       "refused: a list of names in a template's `moduleof`: not yet")
                      (binds (string-append "refused: a template's `abs` or `desc` writes its "
                                            "label as a keyword, its binder after it: "
                                            "`(abs #:t t type)`"))
                      (else (string-append "refused: a template's `val` writes its label as a "
                                           "keyword: `(val #:x type)`")))))))))
;; The last of `xs`, those before it, and the last of types `ts`.
(define last-syn (->* (syns-a) syn)
  (lambda (xs) (if (null? (cdr xs)) (car xs) (last-syn (cdr xs)))))
(define but-last (->* (syns-a) syns-a)
  (lambda (xs) (if (null? (cdr xs)) nil (cons (car xs) (but-last (cdr xs))))))
