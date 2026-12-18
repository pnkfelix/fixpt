;;; One checker for macros, step 2b (`docs/research/macros-one-checker.md`): a `syntax-rules`
;;; clause's template elaborated into the library's constructors, a definition of the type step 2a
;;; gives the clause, for FX-26's checker to check; as the Rust expander's `macros/elaborate.rs`
;;; has it, which says how, the same text. Each clause the expander translated where
;;; `FIXPT_MACRO_WORLDS=1` (`macros-worlds.fx`'s `w-pending`) is said once its macro is defined,
;;; before its templates' checks. On top of `macros-templates.fx`, which it loads and gives on
;;; (`templates-module`'s names the parser takes), so that the parser's instances are one.

(module-parameters ((rs region) (re region) (rm region) (rc region) (rp region)))
(define templates-module ((proj (load-module "fx26:macros-templates.fx") rs re rm rc rp)))
(define macros-module (with templates-module macros-module))
(define files-module (with macros-module files-module))
(define align-module (with files-module align-module))
(define types-module (with align-module types-module))
(define parser-module (with types-module parser-module))
(define reader-types (with parser-module reader-types))
(import reader-types lst dotted vec (type syn))
(import parser-module syn-symbol? syn-symbol (type syns-a))
(import types-module split show-syn syn-keyword? syn-nil? reserved? s-pair s-import s-export s-nil
        s-literal (type sty fails))
(import macros-module macro?)
(define worlds-module (with align-module worlds-module))
(import worlds-module w-pending spaced (type families said-params pending))
(import templates-module kernel-library kernel-entries lib-texts fam-name words-of inner
        shape-number lib-type head-of nth-family count-families (type entry))
(define kernel-worlds (with templates-module kernel-worlds))
(define-type strs (listof string acyclic))

;; The parser's check of macro `n`'s templates (`macros-templates.fx`'s), each of its clauses
;; waiting first said elaborated.
(define template-checks (->* (fails symbol) syns-a)
  (lambda (fail n)
    (begin
      (elaborations-said! n)
      ((with templates-module template-checks) fail n))))
(define elaborations-said! (->* (symbol) unit)
  (lambda (n)
    (let ((ps (get w-pending)))
      (if (any-of? n ps)
          (begin (library-ready!)
                 (set w-pending (others-of n ps))
                 (each-said! (ones-of n ps)))
          #u))))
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
(define each-said! (->* ((listof pending acyclic)) unit)
  (lambda (ps)
    (if (null? ps)
        #u
        (begin
          (%macros:worlds (string-append "elaborated: `" (symbol->string (extract (car ps) 1))
                                         "`: " (clause-elaborated (car ps))))
          (each-said! (cdr ps))))))
;; The library made, once: its entries and families' names (`kernel-library`).
(define library-made (ref bool rs) (new #f))
(define library-ready! (->* () unit)
  (lambda () (if (get library-made) #u (begin (kernel-library) (set library-made #t)))))

;;; ------------------------------------------------------------ types and worlds

;; A world: one of the clause's, `wN`, or one proposed, `?N`, bound in `el-binds` once proposed.
(define el-binds (ref (listof (tupleof string string) acyclic) rs) (new nil))
(define el-count (ref int rs) (new 0))
(define fresh! (->* () string)
  (lambda ()
    (let ((k (get el-count))) (begin (set el-count (+ k 1)) (string-append "?" (int->string k))))))
(define var? (->* (string) bool) (lambda (w) (char=? (string-ref w 0) #\?)))
(define bound-to (->* (string (listof (tupleof string string) acyclic)) strs)
  (lambda (w bs)
    (cond ((null? bs) nil)
          ((string=? w (extract (car bs) 1)) (list (extract (car bs) 2)))
          (else (bound-to w (cdr bs))))))
(define world-found (->* (string) string)
  (lambda (w)
    (if (var? w)
        (let ((b (bound-to w (get el-binds)))) (if (null? b) w (world-found (car b))))
        w)))
;; Worlds `a` and `b` one, if they may be; else left as they are.
(define unify! (->* (string string) unit)
  (lambda (a b)
    (let ((x (world-found a)) (y (world-found b)))
      (cond ((var? x) (if (string=? x y) #u (set el-binds (cons (tuple x y) (get el-binds)))))
            ((var? y) (set el-binds (cons (tuple y x) (get el-binds))))
            (else #u)))))
(define unify-all! (->* (strs strs) unit)
  (lambda (a b)
    (if (or (null? a) (null? b)) #u (begin (unify! (car a) (car b)) (unify-all! (cdr a) (cdr b))))))
;; A world of the clause's type: one proposed and left open is a world of its own, `vN`.
(define type-world (->* (string) string)
  (lambda (w)
    (let ((f (world-found w)))
      (if (var? f) (string-append "v" (substring f 1 (string-length f))) f))))

;; A type of the library, read from a translation's text: 0 a sort (`code`, `binder`, …), its
;; name; 1 a family, its shape's text; each with its worlds; 2 a datum; 3 another, its text.
(define-type ty (tupleof int string strs))
(define sort-word? (->* (string) bool)
  (lambda (h)
    (or (string=? h "code") (string=? h "lambda-code") (string=? h "ident") (string=? h "desc")
        (string=? h "binder") (string=? h "dbinder") (string=? h "form"))))
(define nested? (->* (strs) bool)
  (lambda (ws)
    (and (not (null? ws))
         (or (has-paren? (car ws) 0) (nested? (cdr ws))))))
(define has-paren? (->* (string int) bool)
  (lambda (w i)
    (and (< i (string-length w))
         (or (char=? (string-ref w i) #\() (char=? (string-ref w i) #\)) (has-paren? w (+ i 1))))))
;; Type text `t` read, its `shapeK`s of `fs`, its worlds as written.
(define ty-of (->* (string families) ty)
  (lambda (t fs)
    (if (not (char=? (string-ref t 0) #\())
        (if (or (string=? t "label") (string=? t "kind") (string=? t "datum"))
            (tuple 2 "" nil)
            (tuple 3 t nil))
        (let* ((ws (words-of (inner t))) (h (car ws)) (k (shape-number h)))
          (cond ((nested? (cdr ws)) (tuple 3 t nil))
                ((>= k 0) (if (< k (count-families fs))
                              (tuple 1 (extract (nth-family fs k) 1) (cdr ws))
                              (tuple 3 t nil)))
                ((sort-word? h) (tuple 0 h (cdr ws)))
                (else (tuple 3 t nil)))))))
(define sort-ty? (->* (ty string) bool)
  (lambda (t h) (and (= (extract t 1) 0) (string=? (extract t 2) h))))
;; Type `t` as the library writes it, its worlds as proposed.
(define lib-ty (->* (ty) string)
  (lambda (t)
    (cond ((= (extract t 1) 0)
           (string-append "(m-" (extract t 2) " " (spaced (type-worlds (extract t 3))) ")"))
          ((= (extract t 1) 1)
           (string-append "(" (fam-name (extract t 2)) " " (spaced (type-worlds (extract t 3)))
                          ")"))
          ((= (extract t 1) 2) "datum")
          (else (extract t 2)))))
(define type-worlds (->* (strs) strs)
  (lambda (ws) (if (null? ws) nil (cons (type-world (car ws)) (type-worlds (cdr ws))))))

;;; ------------------------------------------------------------ terms

;; A term: a parameter, a quoted datum, or a constructor applied to its worlds and arguments.
;; Or an own binder made: its name, the world it is from, and its own world, around what is in
;; its scope.
(define-datatype term
  (t-var string) (t-quote string) (t-app string strs (listof term acyclic))
  (t-fresh string string string term))
(define-type terms (listof term acyclic))
;; Term `t` written, its worlds as proposed; each left open onto `el-open`.
(define el-open (ref strs rs) (new nil))
(define rendered (->* (term) string)
  (lambda (t)
    (tagcase t
      (t-var (n) n)
      (t-quote (d) (string-append "'" d))
      (t-fresh (n from own inner)
        (let* ((f (type-world from)) (u (opened! (list f))) (i (rendered inner)))
          (string-append "((proj m-fresh " f " " (get el-result-lib) ") (plambda ((" own " type)) "
                         "(lambda ((" n " (m-own " f " " own "))) " i ")))")))
      (t-app (c ws args)
        (let* ((tw (type-worlds ws))
               (u (opened! tw))
               (f (if (null? tw) c (string-append "(proj " c " " (spaced tw) ")")))
               (as (rendered-each args)))
          (string-append "(" f (if (null? as) "" " ") (spaced as) ")"))))))
(define rendered-each (->* (terms) strs)
  (lambda (ts)
    (if (null? ts) nil (let ((x (rendered (car ts)))) (cons x (rendered-each (cdr ts)))))))
(define opened! (->* (strs) unit)
  (lambda (ws)
    (if (null? ws)
        #u
        (begin
          (if (and (char=? (string-ref (car ws) 0) #\v) (not (str-in? (car ws) (get el-open))))
              (set el-open (append (get el-open) (list (car ws))))
              #u)
          (opened! (cdr ws))))))
(define str-in? (->* (string strs) bool)
  (lambda (x xs) (and (not (null? xs)) (or (string=? x (car xs)) (str-in? x (cdr xs))))))

;;; ------------------------------------------------------------ the library, indexed

;; The library's entries (`kernel-entries`): a kernel form's (0) or definition's (1) members, by
;; the name before their `/i`, in their names' order; a family's (2), by its text, in order.
(define candidates (->* (int string) (listof entry acyclic))
  (lambda (kind h) (by-name (entries-of kind h (get kernel-entries)) nil)))
(define entries-of (->* (int string (listof entry acyclic)) (listof entry acyclic))
  (lambda (kind h es)
    (cond ((null? es) nil)
          ((and (= (extract (car es) 1) kind)
                (string=? h (if (= kind 2) (extract (car es) 2) (head-of (extract (car es) 2)))))
           (cons (car es) (entries-of kind h (cdr es))))
          (else (entries-of kind h (cdr es))))))
(define entry-key (->* (entry) string)
  (lambda (e)
    (if (= (extract e 1) 2)
        (string-append (padded (int->string (extract e 3))) (extract e 2))
        (extract e 2))))
(define padded (->* (string) string)
  (lambda (s) (if (>= (string-length s) 6) s (padded (string-append "0" s)))))
(define by-name (->* ((listof entry acyclic) (listof entry acyclic)) (listof entry acyclic))
  (lambda (es out) (if (null? es) out (by-name (cdr es) (entry-into (car es) out)))))
(define entry-into (->* (entry (listof entry acyclic)) (listof entry acyclic))
  (lambda (e out)
    (cond ((null? out) (list e))
          ((string<? (entry-key e) (entry-key (car out))) (cons e out))
          (else (cons (car out) (entry-into e (cdr out)))))))
;; Entry `e`'s constructor's name in the library.
(define ctor (->* (entry) string)
  (lambda (e)
    (cond ((= (extract e 1) 0) (string-append "k-" (extract e 2)))
          ((= (extract e 1) 1) (string-append "kd-" (extract e 2)))
          (else (string-append (fam-name (extract e 2)) "-" (int->string (extract e 3)))))))

;;; ------------------------------------------------------------ elaborating

;; The clause's parameters, each its name and type; the macro's name; and why it is not
;; elaborated, the first reason found ("" if none is).
(define el-params (ref (listof (tupleof string ty) acyclic) rs) (new nil))
(define el-name (ref symbol rs) (new 'none))
(define el-why (ref string rs) (new ""))
;; The template's own binders' names, by the first pass (`el-finding`); those bound so far, each
;; its name, the world it is from, and its own; the clause's result's type, which `m-fresh` makes;
;; and why it is not elaborated, found where no error is said at once.
(define el-own-names (ref strs rs) (new nil))
(define el-own (ref (listof (tupleof string string string) acyclic) rs) (new nil))
(define el-finding (ref bool rs) (new #f))
(define el-result-lib (ref string rs) (new ""))
(define el-not-yet (ref string rs) (new ""))
(define el-ok? (->* () bool) (lambda () (string=? (get el-why) "")))
(define no! (->* (string) term)
  (lambda (why) (begin (if (el-ok?) (set el-why why) #u) (t-var ""))))
(define param-of (->* (string (listof (tupleof string ty) acyclic)) (listof ty acyclic))
  (lambda (n ps)
    (cond ((null? ps) nil)
          ((string=? n (extract (car ps) 1)) (list (extract (car ps) 2)))
          (else (param-of n (cdr ps))))))
(define el-macro? (->* (string) bool)
  (lambda (h) (or (string=? h (symbol->string (get el-name))) (macro? (string->symbol h)))))
(define head-name (->* (syn) strs)
  (lambda (s)
    (let ((p (split s)))
      (if (and (not (null? p)) (syn-symbol? (car p)))
          (list (symbol->string (syn-symbol (car p))))
          nil))))
(define listish? (->* (syn) bool)
  (lambda (s)
    (tagcase s (lst (items d a b x) (not (null? items))) (dotted (i t d a b x) #t) (else y #f))))

;; Template part `s`, where a `want` is wanted.
(define elab (->* (syn ty) term)
  (lambda (s want)
    (let* ((name (if (syn-symbol? s) (list (symbol->string (syn-symbol s))) nil))
           (p (if (null? name) nil (param-of (car name) (get el-params)))))
      (cond ((not (el-ok?)) (t-var ""))
            ((and (not (null? name)) (string=? (car name) "...")) (no! "an ellipsis: not yet"))
            ((not (null? p)) (param (car name) (car p) want))
            ((and (not (null? name)) (sort-ty? want "binder"))
             (own-bound (car name) (extract want 3)))
            ((and (not (null? name)) (str-in? (car name) (get el-own-names)) (sort-ty? want "code"))
             (own-ref (car name) (car (extract want 3))))
            (else (elab-as s want))))))
;; Own binder `n` bound, where a binder from `ws`' first world to its second is wanted: a world of
;; its own after it.
(define own-bound (->* (string strs) term)
  (lambda (n ws)
    (cond
      ((get el-finding)
       (begin (if (str-in? n (get el-own-names))
                  #u
                  (set el-own-names (append (get el-own-names) (list n))))
              (t-var n)))
      ((own-of n (get el-own))
       (no! (string-append "a template's own binder, `" n "`, bound twice: not yet")))
      ((reserved? n) (no! (string-append "a template's own binder, `" n "`, is a form's name")))
      (else
        (let* ((from (fresh!)) (own (string-append "f" (int->string (own-count (get el-own))))))
          (begin
            (unify! from (car ws))
            (unify! own (car (cdr ws)))
            (set el-own (append (get el-own) (list (tuple n from own))))
            (t-app "m-own-binder" (list from own) (list (t-var n)))))))))
(define own-of (->* (string (listof (tupleof string string string) acyclic)) bool)
  (lambda (n os) (and (not (null? os)) (or (string=? n (extract (car os) 1)) (own-of n (cdr os))))))
(define own-count (->* ((listof (tupleof string string string) acyclic)) int)
  (lambda (os) (if (null? os) 0 (+ 1 (own-count (cdr os))))))
;; The entry of own binder `n`, or of own world `o` (`by-world`), in a list of one.
(define own-entry
  (->* (string bool (listof (tupleof string string string) acyclic))
       (listof (tupleof string string string) acyclic))
  (lambda (x by-world os)
    (cond ((null? os) nil)
          ((string=? x (if by-world (extract (car os) 3) (extract (car os) 1))) (list (car os)))
          (else (own-entry x by-world (cdr os))))))
;; Own binder `n` referred to, code of `w` wanted.
(define own-ref (->* (string string) term)
  (lambda (n w)
    (let ((e (own-entry n #f (get el-own))))
      (if (null? e)
          (no! (string-append "a template's own binder, `" n "`, referred to where it is not "
                              "bound: not yet"))
          (let ((ws (list (extract (car e) 2) (extract (car e) 3))))
            (weakened (t-app "m-ref" ws (list (t-app "m-own-binder" ws (list (t-var n)))))
                      (extract (car e) 3) w))))))
;; Code `t` of world `have`, where code of `want` is wanted: the same world; or, `want` a
;; template's own world after it, weakened through each own binder between them. Else left, for
;; the checker to refuse.
(define weakened (->* (term string string) term)
  (lambda (t have want)
    (let ((h (world-found have)) (w (world-found want)))
      (if (or (string=? h w) (var? w) (var? h))
          (begin (unify! have want) t)
          (let ((e (own-entry w #t (get el-own))))
            (if (null? e)
                t
                (t-app "m-weaken" (list (extract (car e) 2) (extract (car e) 3))
                       (list (t-var (extract (car e) 1))
                             (weakened t have (extract (car e) 2))))))))))
(define elab-as (->* (syn ty) term)
  (lambda (s want)
    (let ((k (extract want 1)) (h (extract want 2)) (ws (extract want 3)))
      (cond
        ((sort-ty? want "code") (code s (car ws)))
        ((sort-ty? want "lambda-code")
         (if (and (not (null? (head-name s))) (string=? (car (head-name s)) "lambda"))
             (let ((c (code s (car ws)))) (t-app "m-as-lambda" (list (car ws)) (list c)))
             (no! "a part where a `lambda` is wanted, not one: not yet")))
        ((sort-ty? want "form") (form s ws))
        ((and (sort-ty? want "desc") (not (null? (head-name s))) (el-macro? (car (head-name s))))
         (no! (string-append "a use of a macro, `" (car (head-name s)) "`: not yet")))
        ((sort-ty? want "desc")
         (cond ((syn-symbol? s)
                (t-app "m-free-desc" (list (car ws)) (list (t-quote (show-syn s)))))
               ((mentions-param? s) (no! "a description with parts: not yet"))
               (else (t-app "m-free-desc" (list (car ws)) (list (t-quote (show-syn s)))))))
        ((sort-ty? want "dbinder") (no! "a template's own description binder: not yet"))
        ((sort-ty? want "binder") (no! "a template's own binder not a name: not yet"))
        ((= k 0) (no! (string-append "a part of sort `" h "` written: not yet")))
        ((= k 1) (family-member s h ws))
        ((= k 2) (t-quote (show-syn s)))
        (else (no! (string-append "a part of type `" h "`: not yet")))))))
;; Pattern variable `n`, of type `t`, where a `want` is wanted.
(define param (->* (string ty ty) term)
  (lambda (n t want)
    (let ((ws (extract t 3)) (vs (extract want 3)))
      (cond
        ;; A use's binder referred to: code of the world after it.
        ((and (sort-ty? t "binder") (sort-ty? want "code"))
         (weakened (t-app "m-ref" ws (list (t-var n))) (car (cdr ws)) (car vs)))
        ;; An expression part, under the template's own binders.
        ((and (sort-ty? t "code") (sort-ty? want "code")) (weakened (t-var n) (car ws) (car vs)))
        ;; An identifier part, an expression (Herman's `id`).
        ((and (sort-ty? t "ident") (sort-ty? want "code"))
         (weakened (t-app "m-ident-code" ws (list (t-var n))) (car ws) (car vs)))
        ;; An expression part where a `lambda` is wanted.
        ((and (sort-ty? t "code") (sort-ty? want "lambda-code"))
         (let ((c (weakened (t-var n) (car ws) (car vs))))
           (t-app "m-as-lambda" vs (list c))))
        ((or (and (= (extract t 1) 0) (= (extract want 1) 0))
             (and (= (extract t 1) 1) (= (extract want 1) 1)))
         (begin
           ;; Only code is weakened yet: another part under the template's own binders is not
           ;; elaborated.
           (if (and (not (null? ws)) (not (null? vs))
                    (not (string=? (world-found (car ws)) (world-found (car vs))))
                    (not (var? (world-found (car vs))))
                    (not (null? (own-entry (world-found (car vs)) #t (get el-own))))
                    (string=? (get el-not-yet) ""))
               (set el-not-yet (string-append "`" n "`, a part not code, under the template's own "
                                              "binder: not yet"))
               #u)
           (unify-all! ws vs) (t-var n)))
        (else (t-var n))))))
(define mentions-param? (->* (syn) bool)
  (lambda (s)
    (if (syn-symbol? s)
        (not (null? (param-of (symbol->string (syn-symbol s)) (get el-params))))
        (let ((p (split s)))
          (and (not (null? p)) (or (mentions-param? (car p)) (mentions-param? (car (cdr p)))))))))
;; An expression the template writes, code of `w`.
(define code (->* (syn string) term)
  (lambda (s w)
    (let ((want (tuple 0 "code" (list w))))
      (cond
        ((tagcase s (vec (i d a b x) #t) (else y #f))
         (no! "an expression of `()` or a vector: not yet"))
        ((syn-nil? s) (no! "an expression of `()` or a vector: not yet"))
        ((not (listish? s))
         (t-app "m-free" (list w) (list (t-quote (show-syn s)))))
        (else
          (let ((h (head-name s)))
            (if (and (not (null? h)) (null? (param-of (car h) (get el-params))))
                (let ((cs (candidates 0 (car h))))
                  (cond ((not (null? cs))
                         (apply-first cs (car (cdr (split s))) want
                                      (string-append "`(" (car h) " …)`")))
                        ((el-macro? (car h))
                         (no! (string-append "a use of a macro, `" (car h) "`: not yet")))
                        ((reserved? (car h))
                         (no! (string-append "a form the kernel has no signature for, `" (car h)
                                             "`: not yet")))
                        (else (construct-or-app s h want))))
                (construct-or-app s h want))))))))
;; A keyword's construction, its tag written or a label part; else an application.
(define construct-or-app (->* (syn strs ty) term)
  (lambda (s h want)
    (let ((label (or (syn-keyword? (car (split s)))
                     (and (not (null? h)) (let ((p (param-of (car h) (get el-params))))
                                            (and (not (null? p)) (= (extract (car p) 1) 2)))))))
      (if (and label (not (null? (candidates 0 "%construct"))))
          (apply-first (candidates 0 "%construct") s want "a construction")
          (apply-first (candidates 0 "%app") s want "an application")))))
;; Definitions the template writes, a form from `ws`'s first world to its second.
(define form (->* (syn strs) term)
  (lambda (s ws)
    (let* ((h (head-name s)) (cs (if (null? h) nil (candidates 1 (car h)))))
      (if (null? cs)
          (no! (string-append "`" (show-syn s) "` where a definition is wanted: not yet"))
          (apply-first cs (car (cdr (split s))) (tuple 0 "form" ws) "a definition")))))
;; `s` as a member of family `f`, of worlds `ws`.
(define family-member (->* (syn string strs) term)
  (lambda (s f ws)
    (let ((cs (candidates 2 f)))
      (if (null? cs)
          (no! (string-append "a family the kernel has not, `" f "`: not yet"))
          (apply-first cs s (tuple 1 f ws) "a part")))))
;; The first of entries `es` whose signature `s` fits, applied to its parts, its result `want`.
(define apply-first (->* ((listof entry acyclic) syn ty string) term)
  (lambda (es s want what)
    (if (null? es)
        (no! (string-append what " the kernel's signatures do not fit: `" (show-syn s) "`"))
        (let ((fit (fits (extract (car es) 4) s)))
          (if (not (extract fit 1))
              (apply-first (cdr es) s want what)
              (let* ((inst (instance (car es))) (params (extract inst 1)) (result (extract inst 2)))
                (begin
                  (if (or (and (= (extract result 1) 0) (= (extract want 1) 0))
                          (and (= (extract result 1) 1) (= (extract want 1) 1)))
                      (unify-all! (extract result 3) (extract want 3))
                      #u)
                  (t-app (ctor (car es)) (extract inst 3)
                         (elab-parts (extract fit 2) params)))))))))
(define elab-parts (->* (syns-a (listof ty acyclic)) terms)
  (lambda (ps ts)
    (if (or (null? ps) (null? ts) (not (el-ok?)))
        nil
        (let ((x (elab (car ps) (car ts)))) (cons x (elab-parts (cdr ps) (cdr ts)))))))
;; Whether `s` has the structure of signature `t`: its pairs, `()` and words; and its other parts,
;; in order.
(define fits (->* (sty syn) (tupleof bool syns-a))
  (lambda (t s)
    (tagcase t
      (s-pair (a d)
        (let ((p (if (tagcase s (vec (i d a b x) #t) (else y #f)) nil (split s))))
          (if (null? p)
              (tuple #f nil)
              (let ((x (fits a (car p))))
                (if (not (extract x 1))
                    (tuple #f nil)
                    (let ((y (fits d (car (cdr p)))))
                      (tuple (extract y 1) (append (extract x 2) (extract y 2)))))))))
      (s-import (u b) (fits u s))
      (s-export (u b) (fits u s))
      (s-nil () (tuple (syn-nil? s) nil))
      (s-literal (w) (tuple (and (syn-symbol? s) (symbol=? (syn-symbol s) w)) nil))
      (else y (tuple #t (list s))))))
;; Entry `e`'s parameters' and result's types, its worlds made new; and those worlds.
(define instance (->* (entry) (tupleof (listof ty acyclic) ty strs))
  (lambda (e)
    (let* ((names (extract e 7)) (fresh (fresh-each names)) (fs (extract e 8)))
      (tuple (instanced-each (extract e 5) names fresh fs)
             (instanced (ty-of (extract e 6) fs) names fresh)
             fresh))))
(define fresh-each (->* (strs) strs)
  (lambda (ns) (if (null? ns) nil (let ((w (fresh!))) (cons w (fresh-each (cdr ns)))))))
(define instanced-each (->* (said-params strs strs families) (listof ty acyclic))
  (lambda (ps names fresh fs)
    (if (null? ps)
        nil
        (cons (instanced (ty-of (extract (car ps) 2) fs) names fresh)
              (instanced-each (cdr ps) names fresh fs)))))
(define instanced (->* (ty strs strs) ty)
  (lambda (t names fresh)
    (if (< (extract t 1) 2)
        (tuple (extract t 1) (extract t 2) (renamed (extract t 3) names fresh))
        t)))
(define renamed (->* (strs strs strs) strs)
  (lambda (ws names fresh)
    (if (null? ws) nil (cons (renamed-one (car ws) names fresh) (renamed (cdr ws) names fresh)))))
(define renamed-one (->* (string strs strs) string)
  (lambda (w names fresh)
    (cond ((null? names) w)
          ((string=? w (car names)) (car fresh))
          (else (renamed-one w (cdr names) (cdr fresh))))))

;;; ------------------------------------------------------------ a clause

;; Clause `p` waiting (`pending`: its macro, its template, its worlds, parameters, result,
;; families, whether its result is open, its loose binders) elaborated: a definition `m-clause` of
;; the clause's type, for FX-26's checker; or `not elaborated: ` and why.
(define clause-elaborated (->* (pending) string)
  (lambda (p)
    (let ((ps (extract p 4)) (fs (extract p 6)))
      (begin
        (set el-name (extract p 1))
        (let ((pre (first-why ps fs)))
          (if (not (string=? pre ""))
              (string-append "not elaborated: " pre)
              ;; The first pass finds the template's own binders; the second, them known,
              ;; elaborates.
              (let ((r (elaborated-pass p nil)))
                (if (and (get el-finding) (not (null? (get el-own-names))))
                    (elaborated-said p (elaborated-pass p (get el-own-names)))
                    (elaborated-said p r)))))))))
;; One pass over clause `p`'s template, its own binders' names `names` (none: the first pass,
;; which finds them): its result's type and its term.
(define-type pass (tupleof ty term (listof (tupleof string ty) acyclic)))
(define elaborated-pass (->* (pending strs) pass)
  (lambda (p names)
    (let ((ps (extract p 4)) (fs (extract p 6)))
      (begin
        (set el-binds nil) (set el-count 0) (set el-open nil) (set el-why "") (set el-not-yet "")
        (set el-own-names names) (set el-own nil) (set el-finding (null? names))
        (let* ((params (clause-params ps fs (extract p 8)))
               (u (set el-params params))
               (r0 (ty-of (extract p 5) fs))
               (result (if (and (extract p 7) (sort-ty? r0 "form"))
                           (tuple 0 "form" (list (car (extract r0 3)) (fresh!)))
                           r0))
               (term (elab (extract p 2) result)))
          (tuple result term params))))))
;; The pass `r` said: the definition, or `not elaborated: ` and why.
(define elaborated-said (->* (pending pass) string)
  (lambda (p r)
    (let ((result (extract r 1)) (params (extract r 3)))
      (cond
        ((not (el-ok?)) (string-append "not elaborated: " (get el-why)))
        ((not (string=? (get el-not-yet) "")) (string-append "not elaborated: " (get el-not-yet)))
        (else
          (let* ((rlib (begin (set el-result-lib (lib-ty result)) (get el-result-lib)))
                 (body (rendered (freshes (reverse (get el-own)) (extract r 2))))
                 (libs (lib-tys params))
                 (all (worlds-all (append (extract p 3) nil) params result))
                 (all (append all (not-in (get el-open) all)))
                 (ws (spaced (typed all))))
            (if (own-in-types? (cons result (tys-of params)))
                "not elaborated: a template's own binder in what its uses define: not yet"
                (string-append "(define* m-clause (poly (" ws ") (subr "
                               (if (null? (get el-own)) "pure" "(maxeff gensym spin)") " ("
                               (spaced libs) ") " rlib "))\n  (plambda (" ws ") (lambda ("
                               (spaced (names-of params)) ") " body ")))\n"))))))))
;; Term `t`, each own binder of `os` (the last first) made around it.
(define freshes (->* ((listof (tupleof string string string) acyclic) term) term)
  (lambda (os t)
    (if (null? os)
        t
        (freshes (cdr os)
                 (t-fresh (extract (car os) 1) (extract (car os) 2) (extract (car os) 3) t)))))
;; Whether an own binder's world is in one of types `ts`.
(define own-in-types? (->* ((listof ty acyclic)) bool)
  (lambda (ts)
    (and (not (null? ts))
         (or (and (< (extract (car ts) 1) 2) (own-in-worlds? (extract (car ts) 3)))
             (own-in-types? (cdr ts))))))
(define own-in-worlds? (->* (strs) bool)
  (lambda (ws)
    (and (not (null? ws))
         (or (not (null? (own-entry (world-found (car ws)) #t (get el-own))))
             (own-in-worlds? (cdr ws))))))
;; Why the clause's parameters or families cannot be written yet, the first; "" if they can.
(define first-why (->* (said-params families) string)
  (lambda (ps fs)
    (let ((p (params-why ps fs)))
      (if (string=? p "") (families-why fs) p))))
(define params-why (->* (said-params families) string)
  (lambda (ps fs)
    (if (null? ps)
        ""
        (let ((w (extract (lib-type (extract (car ps) 2) fs) 2)))
          (if (null? w) (params-why (cdr ps) fs) (car w))))))
(define families-why (->* (families) string)
  (lambda (fs)
    (cond ((null? fs) "")
          ((null? (candidates 2 (extract (car fs) 1)))
           (string-append "a family the kernel has not, `" (extract (car fs) 1) "`: not yet"))
          (else (families-why (cdr fs))))))
;; The clause's parameters typed; where a binder starts, of one bound nowhere a part is
;; (`loose`), proposed: the world after it is its own.
(define clause-params (->* (said-params families strs) (listof (tupleof string ty) acyclic))
  (lambda (ps fs loose)
    (if (null? ps)
        nil
        (let* ((n (extract (car ps) 1)) (t (ty-of (extract (car ps) 2) fs))
               (t (if (and (str-in? n loose) (= (extract t 1) 0))
                      (tuple 0 (extract t 2) (cons (fresh!) (cdr (extract t 3))))
                      t)))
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
